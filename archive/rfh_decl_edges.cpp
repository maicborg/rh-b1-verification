#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
int main(int argc,char**argv){
 if(argc!=4)return 2;
 std::ifstream in(argv[1],std::ios::binary); uint64_t n; in.read((char*)&n,8);
 std::vector<uint32_t>a(n),b(n),c(n),names(n),stamp(n);
 for(auto*p:{&a,&b,&c,&names}) in.read((char*)p->data(),n*4);
 if(!in)return 3;
 std::ifstream decl(argv[2]); std::ofstream out(argv[3]);
 std::string line; uint32_t gen=0; std::vector<uint32_t> todo,refs;
 while(std::getline(decl,line)){
  auto tab=line.find('\t'); if(tab==std::string::npos)return 4;
  std::string id=line.substr(0,tab); std::stringstream roots(line.substr(tab+1));std::string x;
  todo.clear();refs.clear();++gen;if(!gen)return 5;
  while(std::getline(roots,x,','))todo.push_back(std::stoul(x));
  while(!todo.empty()){
   auto i=todo.back();todo.pop_back();if(i>=n)return 6;if(stamp[i]==gen)continue;stamp[i]=gen;
   if(names[i])refs.push_back(names[i]);if(a[i])todo.push_back(a[i]-1);if(b[i])todo.push_back(b[i]-1);if(c[i])todo.push_back(c[i]-1);
  }
  std::sort(refs.begin(),refs.end());refs.erase(std::unique(refs.begin(),refs.end()),refs.end());
  out<<id<<'\t';for(size_t i=0;i<refs.size();i++){if(i)out<<',';out<<refs[i];}out<<'\n';
  if(gen%10000==0)std::cerr<<"DECLARATIONS "<<gen<<"\n";
 }
 return out?0:7;
}
