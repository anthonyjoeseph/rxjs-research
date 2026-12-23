module Own where

f : A
f = b s
  where
    s : B
    s = x , y , z
g : A
g = b o
  where
    o = (x , y , z)
