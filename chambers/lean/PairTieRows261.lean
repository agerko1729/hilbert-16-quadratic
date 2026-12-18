import TiePair261
import TieMark261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Pairs
open Chambers.Affine Chambers.Signs
abbrev M := sourceFields (-1) equalCounts

def baseRow : Profile := (3,3,1,0)
def baseBits : Bits := (true,false,false,true)
def base : Label := (baseRow,baseBits)

open Classical in
def augmented (x : M) : Label × Bool := (label x,decide (label x = base ∧ Tie.rises x))

theorem constant {x y : M} (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    augmented x = augmented y := by
  simp [augmented,invariant h,Tie.invariant h]

def has (b : Label × Bool) := ∃ x : M, augmented x = b ∧ sizes x 0 = (2,2)

theorem other {w : Label} (h : sees (-1) 2 w) (hne : w ≠ base) : has (w,false) := by
  obtain ⟨x,hx,hs⟩ := h
  exact ⟨x,by simp [augmented,hx,hne],hs⟩

theorem peak {p : Params} {b : Bool} (h : Birth p baseRow 2)
    (hc : full (F p,0) (Signs.triple nm np np)) (ht : Tie.higher (F p,0) b) :
    has (base,b) := by
  have hi := hc.1.1
  have ho := h.center (s:=(-1)) (by norm_num [baseRow])
  obtain ⟨⟨g,m⟩,⟨x,hx,hr,hp⟩,hk,hh⟩ := (ho.and_eventually (hc.1.near.and (ht.near hi))).exists
  have hu : sizes x 0 = (2,2) := congrArg Prod.snd hp
  have ha : Chambers.profile x = baseRow := congrArg Prod.fst hp
  have hn : multi x := by change 1 < (sizes x 0).1; rw [hu]; norm_num
  have he : key x = Signs.triple nm np np := by
    rw [key,ite_eq_left hn,hx,code_center hr,hk,hc.2]
  have hg : label x = base := by
    simp [label,base,ha,he,baseBits,flags,Signs.triple,nm,np,sp,sm]
  have hb : angularTag x = 3 := congrArg Prod.fst ha
  have hd : Tie.active x := ⟨hn,hb,by rw [he]; simp [Signs.triple]⟩
  have hf : Tie.higher (x.val,0) b := by
    rw [hx]
    exact hh.centered hr
  refine ⟨x,?_,hu⟩
  cases b
  · have h' : ¬Tie.rises x := fun t => Tie.incompatible (x:=(x.val,0)) (Tie.regular x) hb hf t.2
    simp [augmented,hg,h']
  have h' : Tie.rises x := ⟨hd,hf⟩
  simp [augmented,hg,h']

end Chambers.Pairs
