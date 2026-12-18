import AscendDuetExtract261
import AscendDuetNoBare261
import AscendCounts261
import VacantCover261

/-! Reduction for both marked versions of a (2,1) distribution.
    In the larger chart the pair is always on the sink side. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open Chambers.Affine
open Bautin (model)
open FourCycles (Params)
variable {p : Params} {m : Plane} {x : Dual.Fields (-1)}

structure Core (p : Params) (m : Plane) : Prop extends Data (3,2) p m where
  cool : p.field.trace m<0

theorem core {x : U} (hm : Low (3,2) x.val m) (hd : leadingTag x.val=2)
    (ht : angularTag x.val=3) :
    ∃p a,Core p a ∧ JoinedIn U x.val (-model p) := by
  obtain ⟨p,a,hx,h|h⟩ := frame hm (by norm_num) (by norm_num) hd ht
  · obtain ⟨c,R,ht⟩ := extraction hx h.1
    exact (no_bare ht).elim
  exact ⟨p,a,⟨hx,h.1⟩,h.2⟩

theorem leading (h : (sizes x 0).1=3) : leadingTag x.val=2 := by
  have hn : sizes x 0≠(2,1) := by intro he;rw [he] at h;norm_num at h
  exact (Dual.Tied.degree x).resolve_left (fun he=>hn (Dual.tied_pair (Dual.Tied.zero_degree he)))

theorem major (hx : sizes x 0=(3,2)) :
    ∃p a,Core p a ∧ JoinedIn U (display (false,false) x).val (-model p) := by
  have hm : Low (3,2) x.val 0 := ⟨⟨(occupied_focus x.2.2.2.2.2.1).1,
    by rw [x.2.2.2.1.2];norm_num,x.2.1,hx⟩,x.2.2.2.2.1⟩
  exact core (x:=display (false,false) x) hm (leading (congrArg Prod.fst hx)) (source_three x.2.2.1)

theorem counts {f : Coeff} {n : Plane} (hm : occupied f m) (hn : occupied f n) (he : m≠n) :
    (sizes f m).1=(sizes f m).2+(sizes f n).2 := by
  have hk : (field f).marks={m,n} := by
    symm
    apply (toFinite ({m,n}:Set Plane)).eq_of_subset_of_encard_le (pair_subset hm hn)
    rw [encard_pair he]
    exact FourCycles.at_most_two_nests _
  change (field f).cycles.encard=_
  rw [(FourCycles.disk_marks _).pair hk,encard_union_eq ((FourCycles.disk_marks _).disjoint he)]
  rfl

theorem minor (hx : sizes x 0=(3,1)) :
    ∃a p m,Core p m ∧ JoinedIn U (display (a,!a) x).val (-model p) := by
  obtain ⟨p,ho,hne⟩ := second hx (by norm_num)
  have hn : sizes x p=(3,2) := by
    have he := counts x.2.2.2.2.2.1 ho hne
    rw [hx] at he
    have ht : (1:ℕ∞)+2=1+(sizes x p).2 := (by norm_num : (1:ℕ∞)+2=3) |>.trans he
    have ha : (1:ℕ∞)≠⊤ := by simp
    have hv : (sizes x 0).1=3 := congrArg Prod.fst hx
    exact Prod.ext hv (le_antisymm
      ((ENat.add_le_add_iff_left ha).mp ht.ge) ((ENat.add_le_add_iff_left ha).mp ht.le))
  obtain ⟨⟨a,b⟩,q,ht,hcw,hq⟩ := orient_source x.2.1 ho
  have he : a≠b := by
    rintro rfl
    obtain ⟨r,hr,hs⟩ := suitable_of_oriented ho ht hcw hq
    have hz := unique_clockwise hr.occ x.2.2.2.2.2.1 hr.clockwise x.2.2.2.2.1
    rw [hz,hx,hn] at hs
    norm_num at hs
  have hv : b= !a := by cases a <;> cases b <;> simp_all
  subst b
  have hocc : occupied (orient (a,!a) x) q := occupied_iff.mpr (by rw [←hq,hn];norm_num)
  let y := display (a,!a) x
  have hm : Low (3,2) y.val q := ⟨⟨(occupied_focus hocc).1,ht,y.2,hq.symm.trans hn⟩,hcw⟩
  exact ⟨a,core hm ((oriented_leading _ _).trans (leading (congrArg Prod.fst hx)))
    (source_three ((orient_sign _ _).trans x.2.2.1))⟩

def Paired := ∀p a,Core p a → ∀t b,Core t b → JoinedIn U (model p) (model t)

theorem Paired.bounds (h : Paired) :
    bins (-1) unequalCounts (3,2)≤1 ∧ bins (-1) unequalCounts (3,1)≤1 := by
  constructor
  · apply Cardinal.le_one_iff_subsingleton.mpr
    constructor
    rintro ⟨_,x,rfl,hx⟩ ⟨_,y,rfl,hy⟩
    obtain ⟨p,a,ha,hx⟩ := major hx
    obtain ⟨q,b,hb,hy⟩ := major hy
    exact Subtype.ext (minus_same (a:=false) (b:=false) (mk_eq_of_joined ((hx.trans (joined_reverse (h p a ha q b hb))).trans hy.symm).joined_subtype))
  apply Cardinal.le_one_iff_subsingleton.mpr
  constructor
  rintro ⟨_,x,rfl,hx⟩ ⟨_,y,rfl,hy⟩
  obtain ⟨i,p,a,ha,hx⟩ := minor hx
  obtain ⟨j,q,b,hb,hy⟩ := minor hy
  have hk : ConnectedComponents.mk (display (i,!i) x)=ConnectedComponents.mk (display (j,!j) y) :=
    mk_eq_of_joined ((hx.trans (joined_reverse (h p a ha q b hb))).trans hy.symm).joined_subtype
  have ht := congrArg reflectComponent hk
  simp only [reflectComponent_mk,reflected_display] at ht
  exact Subtype.ext (minus_same ht)

end Chambers.Ascend.Duets
