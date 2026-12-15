// Independent finite checker for the grid saw ribbons W(3,k).
// Input: the two unaltered data files from the working draft, version v0.1.2.
// Build with any C++17 compiler. All checks remain enabled in release builds.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
void require(bool v,const char* what) { if(!v) throw runtime_error(what); }
struct P {
    int x,y;
    P operator+(P b) const {return {x+b.x,y+b.y};}
    P operator-(P b) const {return {x-b.x,y-b.y};}
    bool operator<(P b) const {return x==b.x?y<b.y:x<b.x;}
    bool operator==(P b) const {return x==b.x && y==b.y;}
};
P turn(int d,P a) {
    if(d>=4) a.y=-a.y;
    for(int r=d%4;r;r--) a={-a.y,a.x};
    return a;
}
int inv[8], compose[8][8];
void matrices(){
    for(int d=0;d<8;d++)for(int e=0;e<8;e++){
        int z=0; // (1,2) has eight distinct images
        for(;z<8;z++) if(turn(z,{1,2})==turn(d,turn(e,{1,2}))) break;
        require(z<8,"composition"); compose[d][e]=z;
        if(z==0)inv[d]=e;
    }
}
struct Piece{int r; P pos; int d;};
struct Contact{int d; P t; int l,rank; P witness;};
using Rule=array<int,17>;
vector<Rule> readrules(){
    ifstream f("rules.json");require(bool(f),"open rules.json");
    vector<Rule> rules;string s;
    while(getline(f,s)){
        for(char &c:s) if(c==','||c=='['||c==']') c=' ';
        istringstream ss(s); Rule R;
        if(!(ss>>R[0])) continue;
        for(int j=1;j<17;j++) require(bool(ss>>R[j]),"incomplete rule");
        int t;require(!(ss>>t),"extra columns");
        rules.push_back(R);
    }
    require(rules.size()==916,"rule count");return rules;
}
struct Grid {
    int M,W;vector<int> a;
    Grid(int m):M(m),W(2*m+1),a(W*W){}
    int ix(P p)const{
        if(abs(p.x)>M||abs(p.y)>M)throw runtime_error("outside grid");
        return (M+p.y)*W+M+p.x;
    }
    int& operator()(P p){return a[ix(p)];}
};
struct Test {
    int k,n; array<vector<P>,8> T;set<P> halo;
    vector<Piece> pieces; array<int,5> counts{}; vector<Contact> rules;
    long long pairs=0; int covered=0;
    Test(int k):k(k),n(3*k+1){
        require(k>=18 && k<=120,"example out of test range");
        set<P> shape;
        for(int x=0;x<n;x++)for(int y=0;y<3;y++)shape.insert({x,y+int(x%3==2)});
        shape.insert({n,0});require(shape.size()==9*k+4,"area");
        for(P p:shape){
            for(int d=0;d<8;d++)T[d].push_back(turn(d,p));
            for(int i=-1;i<=1;i++)for(int j=-1;j<=1;j++){
                P q=p+P{i,j};if(!shape.count(q))halo.insert(q);
            }
        }
    }
    void lower(){
        ifstream in("placements.tsv");string header;getline(in,header);
        int r,a,b,c,f,d,g,h,rows=0;
        while(in>>r>>a>>b>>c>>f>>d>>g>>h){
            require(0<=r && r<=4 && d>=0 && d<8 && g*k+h>0,"row data");
            for(int j=0;j<g*k+h;j++){
                pieces.push_back({r,{a*k+b+3*j*(d%2),c*k+f+3*j*(1-d%2)},d});
                counts[r]++;
            }
            rows++;
        }
        require(rows==54 && counts[0]==1 && pieces[0].r==0 && pieces[0].d==0 && pieces[0].pos==P{0,0},"central tile");
        int M=0;
        for(auto &p:pieces)for(P v:T[p.d]){
            P q=p.pos+v;M=max(M,max(abs(q.x),abs(q.y)));
        }
        Grid G(M+3);int W=G.W;
        vector<int> cells;
        for(int layer=0;layer<=4;layer++){
            int before=int(cells.size()); vector<int> todo;
            for(auto &p:pieces)if(p.r==layer){
                bool touches=(layer==0);
                for(P v:T[p.d]){
                    int u=G.ix(v+p.pos);
                    require(G.a[u]==0,"overlapping tiles");
                    G.a[u]=layer+1;cells.push_back(u);
                    if(!touches)for(int j=-1;j<=1;j++)for(int i=-1;i<=1;i++){
                        int neighbour=G.a[u+j*W+i];
                        if(neighbour>0 && neighbour<=layer)touches=true;
                    }
                }
                require(touches,"piece misses earlier patch");
            }
            for(int f=0;f<before;f++)for(int j=-1;j<=1;j++)for(int i=-1;i<=1;i++)
                require(G.a[cells[f]+i+j*W]!=0,"uncovered halo");
            // Flood the occupied cells by edges. Count E,V just once using a
            // distinguished incident cell (top left, then top right, etc.).
            vector<unsigned char> seen(G.a.size());
            todo.push_back(cells[0]);seen[cells[0]]=1;
            long long F=cells.size(),E=0,V=0;
            for(size_t f=0;f<todo.size();f++){
                int u=todo[f];
                for(int v:{u-1,u+1,u-W,u+W})if(G.a[v]&&!seen[v]){
                    todo.push_back(v);seen[v]=1;
                }
                E+=2+(!G.a[u-1])+(!G.a[u-W]);
                V+=1;
                if(!G.a[u-1])V++;
                if(!G.a[u-W]&&!G.a[u-W+1])V++;
                if(!G.a[u-1]&&!G.a[u-W]&&!G.a[u-W-1])V++;
                require(!(G.a[u+W+1]&&!G.a[u+1]&&!G.a[u+W]),"pinch 1");
                require(!(G.a[u+W-1]&&!G.a[u-1]&&!G.a[u+W]),"pinch 2");
            }
            require(todo.size()==cells.size(),"disconnected patch");
            require(V-E+F==1,"Euler check");
        }
        covered=int(cells.size());
        require(pieces.size()==12*k+34 && cells.size()==pieces.size()*T[0].size(),"patch size");
    }
    void upper(const vector<Rule>& params){
        // Encode every translation that overlaps (-1), touches (-2), or
        // has a certificate entry (index+1). All other translations have 0.
        int M=2*n+2,W=2*M+1;
        vector<Grid> D;D.reserve(8);
        long long total=0;
        for(int d=0;d<8;d++){
            D.emplace_back(M);auto &G=D.back();
            for(P v:T[d])for(P u:T[0])G(u-v)=-1;
            for(P u:halo)for(P v:T[d]){
                auto &val=G(u-v);if(!val){val=-2;total++;}
            }
        }
        for(auto R:params){
            auto [d,a,b,e,c,f,g,l,u,v,w,p,q,r,m,n0,o]=R;
            require(0<=d&&d<8&&1<=l&&l<=5&&e>=0&&g>=0&&e+g<=1,"contact fields");
            for(int j=0;j<((e||g)?k-5:1);j++){
                P pos{3*a*k+b+3*e*j,3*c*k+f+3*g*j};
                auto &val=D[d](pos);require(val==-2,"duplicate or non-contact");
                int rank=u*k+v*j+w;
                require(rank>0 || (rank==-1 && l<5),"invalid rank");
                rules.push_back({d,pos,l,rank,{p*k+q*j+r,m*k+n0*j+o}});
                val=int(rules.size());
            }
        }
        require(total==rules.size(),"omitted contact");
        for(int j=0;j<int(rules.size());j++){
            const Contact &A=rules[j];int di=inv[A.d];
            if(A.rank<0){
                int id=D[di](turn(di,P{0,0}-A.t));
                require(id>0 && rules[id-1].rank>0 && rules[id-1].l==A.l,"bad reversal");
                continue;
            }
            require(halo.count(A.witness)==1,"bad witness");
            // For each orientation and local cell there is exactly one
            // translation putting that cell on A's witness.
            for(int d=0;d<8;d++)for(P v:T[d]){
                P shift=A.witness-v;
                int id=D[d](shift);
                if(id<=0)continue;
                const Contact &B=rules[id-1];
                if(B.l<A.l || (B.l==A.l&&B.rank>0&&B.rank<A.rank))continue;
                ++pairs;
                require(id!=j+1,"A covers its own witness");
                P relative=turn(di,shift-A.t);
                // Outside the difference box overlap or contact is impossible.
                int z=compose[di][d];
                int val=D[z](relative);
                require(val==-1 || (val>0 && rules[val-1].l<A.l),"unresolved pair");
            }
        }
    }
    void report(){
        cout<<k<<','<<T[0].size();
        for(int r:counts)cout<<','<<r;
        cout<<','<<pieces.size()<<','<<covered<<','<<rules.size()<<','<<pairs<<",4,4"<<endl;
    }
};
int main(int argc,char **argv){
    try{
        matrices();auto params=readrules();
        int lo=92,hi=111;if(argc==3){lo=stoi(argv[1]);hi=stoi(argv[2]);}
        require(lo<=hi&&lo>=18&&hi<=120,"check range");
        cout<<"teeth,squares,centre,layer1,layer2,layer3,layer4,copies,patch_cells,contacts,pairs,lower,upper"<<endl;
        for(int k=lo;k<=hi;k++){
            Test t(k);t.lower();t.upper(params);t.report();
        }
    }catch(const exception& e){cerr<<"FAIL "<<e.what()<<endl;return 1;}
}
