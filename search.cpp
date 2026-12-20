// Standalone C++20 replay of the parallel-tempering search.
// Build with g++ -O3 -std=c++20 -ffp-contract=off search.cpp -o search
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <utility>
using namespace std;
using Row = uint32_t;
constexpr int N = 22;
using Graph = array<Row,N>;
using Counts = array<int,N>;
uint64_t state;
Row random32() {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return Row(state);
}
Row bit(int i) { return Row(1) << i; }
Row pick(Row x) {
    int index = random32() % popcount(x);
    while (index--) x &= x-1;
    return x & -x;
}
Graph start() {
    Graph g{};
    for (int i=0; i<N; ++i) {
        g[i] = bit((i+N/2)%N);
        for (int j=1; j<=4; ++j)
            g[i] |= bit((i+j)%N) | bit((i+N-j)%N);
    }
    return g;
}
Counts incident(const Graph& g) {
    Counts t{};
    for (int i=0; i<N; ++i) {
        for (Row b=g[i]; b; b&=b-1)
            t[i] += popcount(g[i] & g[countr_zero(b)]);
        t[i] /= 2;
    }
    return t;
}
// Swap equal-size subsets of two exclusive neighborhoods.
bool mutate(Graph& g) {
    int a=random32()%N, b=random32()%N;
    if (a==b) return false;
    Row x=g[a]&~(g[b]|bit(b)), y=g[b]&~(g[a]|bit(a));
    if (popcount(x)<2) return false;
    Row c=pick(x), d=pick(y);
    if ((random32()&7)==0 && popcount(x)>=4) {
        c |= pick(x^c);
        d |= pick(y^d);
    }
    g[a] ^= c|d;
    g[b] ^= c|d;
    for (Row z=c|d; z; z&=z-1)
        g[countr_zero(z)] ^= bit(a)|bit(b);
    return true;
}
bool accept(double logRatio) {
    return logRatio>=0 || random32()<4294967296.0*exp(logRatio);
}
int main(int argc, char** argv) {
    if (argc!=2 || (string(argv[1])!="A" && string(argv[1])!="B")) {
        cerr<<"Usage: search A or search B\n"; return 2;
    }
    bool first=argv[1][0]=='A';
    state=first?123:115;
    int steps=first?123:190;
    double slope=first?1.03:1.01, penalty=first?1.0:0.4;
    auto energy=[&](const Counts& t, int& missing) {
        int total=0,sq=0,diff=0;
        uint64_t seen=0;
        for (int i=0; i<N; ++i) {
            total+=t[i]; sq+=t[i]*t[i]; seen|=1ULL<<t[i];
            for (int j=0; j<i; ++j) diff+=abs(t[i]-t[j]);
        }
        missing=N-popcount(seen);
        return missing*penalty+sq-total*total/22.0-slope*diff+885.5*(2*slope-1);
    };
    constexpr int L=32;
    Graph pool[L];
    double temp[L],cost[L];
    int missing=0;
    for (int i=0;i<L;++i) {
        pool[i]=start();
        temp[i]=0.235*exp(0.107*i);
        cost[i]=energy(incident(pool[i]),missing);
    }
    for (int round=0; round<10000; ++round) {
        for (int i=0;i<L;++i) for (int k=0;k<steps;++k) {
            Graph h=pool[i];
            if (!mutate(h)) continue;
            auto t=incident(h);
            double f=energy(t,missing);
            if (!missing) {
                // Relabel by increasing incident count and print row masks.
                for (int x=0;x<=36;++x) for (int a=0;a<N;++a) if(t[a]==x) {
                    Row row=0;
                    for (int b=0;b<N;++b) if (h[a]&bit(b)) {
                        int rank=0;
                        for(int y:t) rank+=(y<t[b]);
                        row|=bit(rank);
                    }
                    cout<<row<<" ";
                }
                cout<<"\n"; return 0;
            }
            if (accept((cost[i]-f)/temp[i])) {pool[i]=h; cost[i]=f;}
        }
        for (int i=round%2;i+1<L;i+=2)
            if (accept((cost[i]-cost[i+1])*(1/temp[i]-1/temp[i+1]))) {
                swap(pool[i],pool[i+1]); swap(cost[i],cost[i+1]);
            }
    }
    cerr<<"Search limit reached. No inference of nonexistence.\n";
    return 1;
}
