#pragma once
// Unit-index allocator. The tail layouts and mask policy are built in.
// Operations are serialized by the caller. Free only complete, live handles.
#include <array>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

namespace three {
struct Policy {
    using Mask=std::uint64_t;
    static constexpr Mask allowed=0x1bfecbfb53f89ULL;
    static constexpr Mask forbidden[]={
        0x0000000100081ULL,
        0x0000000810001ULL,
        0x0000080800009ULL,
        0x0000000212009ULL,
        0x0800000800409ULL,
        0x0010080000809ULL,
        0x0010000012009ULL,
        0x0000081100801ULL,
        0x0000001112001ULL,
        0x0002080000901ULL,
        0x0000080240900ULL,
        0x0008000052400ULL,
        0x0000800812400ULL,
        0x0000000201980ULL,
        0x0000000202980ULL,
        0x0000080200909ULL,
        0x0000080200a09ULL,
        0x0008000012409ULL,
        0x0002000012481ULL,
        0x0002000012501ULL,
        0x0002000012901ULL,
        0x0000000852408ULL,
        0x0000000152480ULL,
        0x0000000152500ULL,
        0x0000000252480ULL,
        0x0000000252500ULL,
        0x0000000252900ULL
    };
    static constexpr std::size_t mask_bytes=sizeof(allowed)+sizeof(forbidden);
    std::array<std::vector<std::string>,24> layouts;
    Policy(){
        layouts[1]={"1"};
        layouts[2]={"31"};
        layouts[3]={"1","721"};
        layouts[4]={"711","721"};
        layouts[5]={"7135601"};
        layouts[6]={"7131","60431"};
        layouts[7]={"711","721","60431"};
        layouts[8]={"7131","5601","60431"};
        layouts[9]={"420","711","7131","60431"};
        layouts[10]={"60431","60431","713531"};
        layouts[11]={"60431","60431","71353431"};
        layouts[12]={"5601","60431","60431","713531"};
        layouts[13]={"711","7131","60431","60431","60431"};
        layouts[14]={"711","711","721","60431","60431","60431"};
        layouts[15]={"711","7131","5601","60431","60431","60431"};
        layouts[16]={"400","60431","7135603536335603531"};
        layouts[17]={"711","60431","60431","60431","60431","713531"};
        layouts[18]={"60431","60431","60431","60431","71353633531"};
        layouts[19]={"711","5601","60431","60431","60431","60431","713531"};
        layouts[20]={"711","711","7131","60431","60431","60431","60431","60431"};
        layouts[21]={"711","711","711","721","60431","60431","60431","60431","60431"};
        layouts[22]={"400","60431","60431","60431","7135603531","7135603531"};
        layouts[23]={"400","60431","60431","60431","713560353633531"};
    }
    static Mask candidates(Mask starts,Mask busy) {
        const Mask pair=busy|(busy>>1),triple=pair|(busy>>2);
        Mask result=allowed & ~(busy|(pair<<17)|(triple<<34));
        for(Mask f:forbidden){
            Mask missing=f & ~starts;
            if((missing & (missing-1))==0) result &= ~missing;
        }
        return result;
    }
};

class Pool {
    using U=std::uint32_t;
    struct Cell {
        int offset=0,live=0,n=0;
        U busy=0;
        Policy::Mask starts=0;
        const std::string *word=nullptr;
        std::array<int,3> prev{-1,-1,-1},next{-1,-1,-1},choice{-1,-1,-1};
    };
    const Policy& policy;
    std::vector<Cell> cells;
    int budget,volume=0,extent=0;
    std::array<int,3> head{-1,-1,-1};
    static U mask(int j,int k){return ((U(1)<<k)-1)<<j;}
    static Policy::Mask bit(int j,int k){return Policy::Mask(1)<<(j+17*(k-1));}
    static int choose(const Cell& x,int k,Policy::Mask candidates) {
        if(!x.word) {
            if(x.live>=(k==3?9:10))return -1;
            U opts=(candidates>>(17*(k-1))) & ((1U<<17)-1);
            return opts ? __builtin_ctz(opts) : -1;
        }
        for(int j=0;j+k<=x.n;++j)
            if(!(x.busy&mask(j,k)) && (((*x.word)[j]-'0')&(1<<(k-1))))return j;
        return -1;
    }
    void refresh(int i){
        Cell& c=cells[i];
        auto opts=c.word ? 0 : Policy::candidates(c.starts,c.busy);
        for(int t=0;t<3;++t){
            if(c.choice[t]>=0){
                int p=c.prev[t],q=c.next[t];
                if(p<0)head[t]=q;
                else cells[p].next[t]=q;
                if(q>=0)cells[q].prev[t]=p;
            }
            c.choice[t]=choose(c,t+1,opts);
            if(c.choice[t]>=0){
                int q=head[t];
                c.prev[t]=-1;c.next[t]=q;
                if(q>=0)cells[q].prev[t]=i;
                head[t]=i;
            }
        }
    }
    void append(const std::string *s){
        Cell c;
        c.offset=extent;c.word=s;c.n=s?int(s->size()):17;
        extent+=c.n;
        cells.push_back(c);
        refresh(int(cells.size())-1);
    }
    void fixed(int m){
        while(m>22){
            for(const auto& w:policy.layouts[23])append(&w);
            m-=18;
        }
        for(const auto& w:policy.layouts[m])append(&w);
    }
public:
    struct Handle {int start, length, cell;};
    // The immutable policy must outlive every pool referencing it.
    Pool(const Policy& p,int m,bool adaptive=true):policy(p),budget(m){
        if(m<=0||m>1000000000)throw std::invalid_argument("budget");
        int groups=adaptive?(m-1)/30:0;
        for(int i=0;i<groups;i++){
            for(int j=0;j<3;j++)append(nullptr);
            append(&p.layouts[23][0]); // 400, one exclusive triple
        }
        fixed(m-30*groups);
    }
    Pool(Policy&&,int,bool=true)=delete;
    int capacity()const{return extent;}
    int used()const{return volume;}
    std::size_t cell_bytes()const{return cells.size()*sizeof(Cell);}
    Handle allocate(int k){
        if(k<1||k>3||volume+k>budget)throw std::invalid_argument("request outside contract");
        int i=head[k-1];
        if(i<0)throw std::logic_error("certificate failed");
        auto& c=cells[i];
        int j=c.choice[k-1];
        c.busy|=mask(j,k);
        if(!c.word)c.starts|=bit(j,k);
        volume+=k;c.live+=k;
        refresh(i);
        return {c.offset+j,k,i};
    }
    void release(Handle h){
        Cell& c=cells.at(h.cell);int j=h.start-c.offset,k=h.length;
        if(j<0||k<1||k>3||j>c.n-k||(c.busy&mask(j,k))!=mask(j,k))
            throw std::invalid_argument("invalid handle");
        c.busy^=mask(j,k);
        if(!c.word)c.starts^=bit(j,k);
        c.live-=k;volume-=k;
        refresh(h.cell);
    }
};
}
