import SctBackDeep261
import OneOrbit261

/-! The signed-sink pair reduces to a five-parameter
    low-index model. Row counts follow if the stated
    reach conditions hold. -/
open Set
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open FourCycles (Params)
open Bautin (model)
variable {x y z : Row}

def PairModel := {g | ∃ (p : Params) (m : Plane), Core p m ∧ model p=g ∧ g∈U ∧ sizes g m=(2,2)}

theorem doubles_remainder (hx : x∈doubles) : Positive (reflect x) ∨ ∃ g∈PairModel,JoinedIn U (-x.val) g := by
  rcases dichotomy hx with h|h
  · left;exact h
  obtain ⟨hf,hs,_,_,_,he⟩ := row_spec x hx.1
  have hz : sizes (reflect x) 0=(2,2) := by
    rw [he]
    exact Prod.ext (x.2.2.2.2.2.2.trans hx.2) hx.2
  have ht : reverse (reflect x)= -x.val := by simp only [reverse,reflect_neg,reflect_twice]
  have hh : Positive (reverse (reflect x)) := ht.symm ▸ h
  obtain ⟨P,hP⟩ := backward hh hf hs (occupied_iff.mpr (by rw [hz];norm_num))
  obtain ⟨p,m,h,hj,he⟩ := hP.core (by rw [hz];norm_num)
  right
  exact ⟨model p,⟨p,m,h,rfl,hj.target_mem,he.symm.trans ((reverse_sizes _).trans hz)⟩,ht ▸ hj⟩

def PairsJoin := ∀ g∈PairModel,∀ k∈PairModel,JoinedIn U g k
def Flank (b : Bool) (x : Row) := if b then Positive (reflect x) else ∃ g∈PairModel,JoinedIn U (-x.val) g

theorem row_reaches (h : x∈doubles) : ∃ b,Flank b x :=
  (doubles_remainder h).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)

theorem PairsJoin.compare (h : PairsJoin) {b : Bool} (hx : x∈doubles) (hy : y∈doubles)
    (h₁ : Flank b x) (h₂ : Flank b y) : ConnectedComponents.mk x=ConnectedComponents.mk y := by
  cases b
  · obtain ⟨g,hg,h₁⟩:=h₁
    obtain ⟨k,hk,h₂⟩:=h₂
    apply row_component
    simpa only [neg_neg] using joined_reverse ((h₁.trans (h _ hg _ hk)).trans h₂.symm)
  exact row_front hx hy h₁ h₂

theorem PairsJoin.alternative (h : PairsJoin) (hx : x∈doubles) (hy : y∈doubles) (hz : z∈doubles)
    (he : ConnectedComponents.mk y≠ConnectedComponents.mk z) :
    ConnectedComponents.mk x=ConnectedComponents.mk y ∨ ConnectedComponents.mk x=ConnectedComponents.mk z := by
  obtain ⟨a,ha⟩ := row_reaches hx
  obtain ⟨b,hb⟩ := row_reaches hy
  obtain ⟨c,hc⟩ := row_reaches hz
  by_cases k : a=b
  · exact .inl (h.compare hx hy (k ▸ ha) hb)
  by_cases k' : a=c
  · exact .inr (h.compare hx hz (k' ▸ ha) hc)
  have e : b=c := by cases a <;> cases b <;> cases c <;> simp_all
  exact (he (h.compare hy hz (e ▸ hb) hc)).elim

theorem row_witness (a : Bool) :
    ∃ x∈doubles,Pairs.label x=((3,1,1,0),(true,a,false,false)) := by
  have h : Pairs.sees (-1) 2 ((3,1,1,0),(true,a,false,false)) := by
    cases a
    · exact Pairs.Ten.observed 2
    exact Pairs.Ten.observed 3
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,⟨congrArg Prod.fst hx,congrArg Prod.snd he⟩,hx⟩

def bit (x : Row) := (Pairs.label x).2.2.1

theorem PairsJoin.traces (h : PairsJoin) (hx : x∈doubles) (hy : y∈doubles) (hk : bit x=bit y) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨z,hz,hb⟩ := row_witness (!bit x)
  have he : bit x≠bit z := by
    have he : bit z=(!bit x) := congrArg (fun u => u.2.2.1) hb
    rw [he];cases bit x <;> decide
  have hn : ConnectedComponents.mk x≠ConnectedComponents.mk z :=
    fun h => he (congrArg (fun u => u.2.2.1) (Pairs.invariant h))
  have hm : ConnectedComponents.mk y≠ConnectedComponents.mk z :=
    fun h => he (hk.trans (congrArg (fun u => u.2.2.1) (Pairs.invariant h)))
  exact (h.alternative hx hy hz hm).resolve_right hn

theorem PairsJoin.count (h : PairsJoin) : (ConnectedComponents.mk '' doubles).encard=2 := by
  obtain ⟨x,hx,he⟩ := row_witness false
  obtain ⟨y,hy,hf⟩ := row_witness true
  have hn : ConnectedComponents.mk x≠ConnectedComponents.mk y := by
    intro h
    have hh := Pairs.invariant h
    rw [he,hf] at hh
    simpa using congrArg (fun u => u.2.2.1) hh
  rw [show ConnectedComponents.mk '' doubles={ConnectedComponents.mk x,ConnectedComponents.mk y} by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩;exact h.alternative hz hx hy hn
    rintro _ (rfl|rfl)
    · exact mem_image_of_mem _ hx
    exact mem_image_of_mem _ hy,encard_pair hn]

def SinglesReach := ∀ f, sizes f 0=(1,1) → Base.frontHigh f ∨ Base.backLow f → Base.negativeAccess f
theorem SinglesReach.access (h : SinglesReach) (hx : x∈singles) : Base.negativeAccess (reflect x) :=
  (singles_remainder hx).elim id (h _ ((row_spec _ hx.1).2.2.2.2.2.trans hx.2))

theorem SinglesReach.compare (h : SinglesReach) (hx : x∈singles) (hy : y∈singles) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := row_cool (h.access hx) (h.access hy)

theorem SinglesReach.count (h : SinglesReach) : (ConnectedComponents.mk '' singles).encard=1 := by
  obtain ⟨x,hx,he⟩ := OneOrbit.realized1 1
  have hv : x∈singles := ⟨congrArg (fun u=>u.1.1) hx,he⟩
  rw [show ConnectedComponents.mk '' singles={ConnectedComponents.mk x} by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩;exact h.compare hz hv
    exact singleton_subset_iff.mpr (mem_image_of_mem _ hv),encard_singleton]

end Chambers.Sct
