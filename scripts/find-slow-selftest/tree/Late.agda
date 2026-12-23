module Late where

a : T
a = T                         -- COST 0.4
b : T
b = T                         -- COST 0.4
c : T
c = T                         -- COST 0.4
module M = Big a              -- COST 1.2
d : T
d = T
