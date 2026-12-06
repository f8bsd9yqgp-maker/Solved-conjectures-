from functools import cache
n=15;F=(1<<n)-1
def r(b,i):return (b<<i|b>>(n-i))&F
def bad(b):
 return (b&r(b,1)&r(b,2)).bit_count()>1 or bool(b&r(b,1)&r(b,3)&r(b,4))
def bits(s):
 while s:
  a=s&-s;s^=a;yield a
@cache
def w(m,b):
 if bad(b):return False
 if m|b==F:return True
 if m.bit_count()==b.bit_count():
  return all(w(m,b|a) for a in bits(F^(m|b)))
 return any(w(m|a,b) for a in bits(F^(m|b)))
assert not w(0,1)
print(w.cache_info(),flush=True)
table={}
@cache
def visit(m,b):
 if bad(b):return
 for a in bits(F^(m|b)):
  mp=m|a
  for c in bits(F^(mp|b)):
   if not w(mp,b|c):break
  else:raise ValueError((m,b))
  table[(b<<15)|mp]=c.bit_length()-1
  visit(mp,b|c)
visit(0,1)
print(len(table),visit.cache_info(),flush=True)
with open('strategy.txt','w') as f:
 for k,v in sorted(table.items()):
  f.write(''.join(chr(65+((k>>(5*i))&31)) for i in range(6))+chr(65+v))
