import OvalEntry261

/-! Complete coverage of the one-direction, degree two
sector with exactly two simple finite zeros and a single
cycle in each nest. -/
open Set
noncomputable section
namespace Chambers.Fence.Parity
open Offset (Raw)
open Chambers.Affine
variable {p : Raw} {m n : Plane} {s : ℝ}

theorem companion (h : Ends p m n) (hs : sizes p.make m=(2,1)) : sizes p.make n=(2,1) := by
  convert h.companion (a:=1) (b:=1) (by convert hs using 1;norm_num) using 1;norm_num

theorem profile {x : Dual.Fields 1} (ht : leadingTag x=2) (hv : (Zeros.saddles x).ncard=0) :
    Pop x.val := by
  refine ⟨x.2.1,ht,?_,hv⟩
  by_contra he
  have hg := x.2.2.1
  norm_num [sigma,he] at hg

theorem small {x : Dual.Fields 1} (h : Pop x.val) (hn : sizes x.val 0=(2,1)) :
    Dual.Tied.identified x (some (.low,false)) := by
  obtain ⟨p,m,n,he,hf,hj,_,ht⟩ := h.once x.2.2.2.1.1 (by rw [x.2.2.2.1.2];exact zero_lt_one)
    x.2.2.2.2.1 (congrArg Prod.snd hn)
  exact (reached he hf (ht.trans hn) (companion he (ht.trans hn))).prepend hj

theorem covered {x : Dual.Fields 1} (ht : leadingTag x=2) (hv : (Zeros.saddles x).ncard=0)
    (hn : sizes x.val 0=(2,1)) : ConnectedComponents.mk x∈Dual.Tied.subset 1 :=
  ⟨x,Dual.Tied.covers.mpr ⟨_,small (profile ht hv) hn⟩,rfl⟩

theorem count_join {f g : Coeff} (h : JoinedIn U f g) : (field f).cycles.encard=(field g).cycles.encard := by
  have hv := mk_eq_of_joined h.joined_subtype
  have ht : (sphereOrbits f).encard = (sphereOrbits g).encard :=
    Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp hv) mem_connectedComponent
  rwa [sphere_count_eq (nonneutral h.source_mem),sphere_count_eq (nonneutral h.target_mem)] at ht

theorem nominal {f : Coeff} (h : Dual.Tied.Access (reflect f) (2,-1,-2)) : (field f).cycles.encard=2 := by
  obtain ⟨x,hx,hx',_⟩ := Dual.Tied.concrete (some (.low,false)) rfl
  exact (congrArg Prod.fst (sizes_reflect f 0)).trans ((count_join (h.join hx)).trans (congrArg Prod.fst (congrArg Prod.snd hx')))

theorem opposed (h : Ends p m n) (hf : p.make∈U) (hb : 0<p.B) (hm : 0<tr p.make m)
    (hn : tr p.make n<0) (hc : (field p.make).cycles.encard<4) : (field p.make).cycles.encard=2 := by
  obtain ⟨w⟩ := Tests.roots (p:=p) (mul_pos (mul_pos hb (show 0<1+2*p.q by linarith only [h.lo])) h.offset)
  have hh := Two.normalized h hb hm hn w
  have hj := Two.from_model w hb hf
  exact (count_join hj).trans (nominal (hh.access hj.target_mem (Two.Crest.few hj hc)))

theorem two_one (h : Ends p m n) (hf : p.make∈U) (hm : sizes p.make m=(3,2)) :
    0<p.B ∧ tr p.make m<0 ∧ tr p.make n<0 ∧ sizes p.make n=(3,1) := by
  have hn : sizes p.make n=(3,1) := by
    convert h.companion (a:=2) (b:=1) (by convert hm using 1;norm_num) using 1;norm_num
  have hb := both h (present (by rw [hm];norm_num)) (present (by rw [hn];norm_num))
  have hv := lower h hf (congrArg Prod.snd hn)
  refine ⟨hb,?_,hv,hn⟩
  rcases lt_or_gt_of_ne (trace_ne_zero hf m h.top h.dm) with ha|ha
  · exact ha
  have hc : (field p.make).cycles.encard=3 := congrArg Prod.fst hm
  have he := opposed h hf hb ha hv (by rw [hc];norm_num)
  rw [hc] at he
  norm_num at he

theorem pair {x : Dual.Fields 1} (h : Pop x.val) (hn : sizes x.val 0=(3,2)) :
    ∃(p : Raw) (m n : Plane),Ends p m n ∧ p.make∈U ∧ sizes p.make m=(3,2) ∧ JoinedIn U x.val (-p.make) := by
  obtain ⟨p,m,n,he,hf,hj|hj⟩ := h.enter x.2.2.2.1.1 (by rw [x.2.2.2.1.2];exact zero_lt_one) x.2.2.2.2.1
  swap
  · exact ((two_one he hf (hj.2.2.trans hn)).2.1.not_gt hj.2.1).elim
  have hv := opp_joined hf
  have ht := orient_joined (true,false) hv
  change JoinedIn U (- -p.make) (-(opp p).make) at ht
  rw [neg_neg] at ht
  exact ⟨_,_,_,he.opp,hv.target_mem,(opp_sizes p n).symm.trans (hj.2.2.trans hn),hj.1.trans ht⟩
end Chambers.Fence.Parity