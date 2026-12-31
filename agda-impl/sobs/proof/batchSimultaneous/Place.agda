{-# OPTIONS --safe --guardedness #-}

-- WHERE A BATCHER SUBSCRIBED AT `p` PUTS WHAT IT READS AND SHOWS, by the
-- row of its source each belongs to.  Every place is under that row, in
-- its instant, but one: `oq`, where the end of the row's instant is told,
-- past everything of the instant that asked no later.
module sobs.proof.batchSimultaneous.Place where

open import Data.List using ([_])

open import denotation.Position using (Pos; ix; last; sub; shutAt; _⊕_)

-- Where a row's lane hears its instant's end, and shows the row.
up-lane low-lane : Pos → Pos
up-lane s  = (s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
low-lane s = (s ⊕ [ ix 1 ]) ⊕ [ ix 1 ]

module Place (p : Pos) where
  -- The run batched is subscribed at `src`, and read at `g`.
  src b g q₁ : Pos
  src = p ⊕ [ ix 1 ]
  b   = p ⊕ [ ix 0 ]
  g   = (b ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
  q₁  = b ⊕ [ ix 1 ]

  -- Where a row of the run is told; where `done` is, and where the body
  -- has ended by.
  tq dp de : Pos → Pos
  tq q = q ⊕ [ sub g ]
  dp c = (tq c ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
  de c = (tq c ⊕ [ ix 1 ]) ⊕ [ last ]

  -- Where a row of the run is read; where the end of its instant is, as
  -- it asked for it; and where the run's end is.
  rq oq dq : Pos → Pos
  rq q = low-lane (tq q ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
  oq q = shutAt (up-lane (tq q ⊕ [ ix 1 ])) ⊕ [ ix 0 ]
  dq c = (dp c ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

  -- Where what a row read released is shown.
  shows : Pos → Pos
  shows z = (z ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
