module Second where

module ToldSecond (source : Program Input) (reader : Program Output)
  (sourceFits : ∀ x → Fits (enter source x) (place source x) (hold source x) (after source x))
  (readerFits : ∀ x → Fits (enter reader x) (place reader x) (hold reader x) (after reader x))
  (sourceKept : ∀ x y → x before y → Kept (enter source x) (enter source y) (place source y) (hold source y))
  (readerKept : ∀ x y → x before y → Kept (enter reader x) (enter reader y) (place reader y) (hold reader y))
  (apart : ∀ x y → enter source x before enter reader y → Apart (place source x) (place reader y) (hold reader y))
  (reads : ∀ x → after source x before enter reader x → Reads (hold source x) (hold reader x) (after reader x)) where
  postulate
    a : Set
