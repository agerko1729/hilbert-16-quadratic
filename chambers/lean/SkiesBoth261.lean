import SkiesOrder261
import DuplexReach261
import NodeTable261

/-! Coverage of the two-nest, three-direction, positive leading
degree chambers with an affine saddle. No cycle count is assumed. -/
open Set
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Chart
variable {f g : Coeff} {x y : Dual.Fields (-1)}

def Canonical (f : Coeff) := ∃w : Trine.Data,w.Roots ∧ Binest.Twins w.f ∧ JoinedIn U f w.f
theorem Ready.canonical (h : Ready f) (hf : f∈U) (ha : Anchor f) (ht : Binest.Twins f) : Canonical f := by
  obtain ⟨w,M,u,hw,hm⟩ := h
  have hp := ht.push hm.inverse
  have he := hw.twins hp
  have hd := ha.direct hm (fun _ hq=>hw.aligned (.inl (Binest.occ_present he.1)) hq)
  exact ⟨w,hw,hp,(hm.joined hd (hm.regular.mp hf)).symm⟩

theorem Canonical.join (h : Canonical f) (g' : Canonical g) : JoinedIn U f g := by
  obtain ⟨w,hw,ht,hj⟩ := h
  obtain ⟨u,hu,ht',hj'⟩ := g'
  obtain ⟨p,q⟩ := hw.twins ht
  obtain ⟨r,s⟩ := hu.twins ht'
  exact (hj.trans (hw.dual_join hu (Binest.occ_present p) (Binest.occ_present q) (Binest.occ_present r)
    (Binest.occ_present s) hj.target_mem hj'.target_mem)).trans hj'.symm

theorem Canonical.row (h : Canonical f) : profile f=(3,1,2,1) := by
  obtain ⟨w,hw,ht,hj⟩ := h
  rw [Duet.joined_profile hj]
  obtain ⟨hp,hr⟩ := hw.twins ht
  have he := hw.two_sources hr
  have hv : w.p∈Zeros.sinks w.f := ⟨hw.marked.1.1,hw.marked.1.2,hw.neg_west hp⟩
  have hh : (Zeros.sinks w.f).Finite :=
    (Zeros.finite (leading_of_good_infinity hw.chart.infty.1) hw.regular_roots).subset fun _ hx=>hx.1
  have hx := ncard_le_ncard (singleton_subset_iff.mpr hv) hh
  rw [ncard_singleton] at hx
  have hl : leadingTag w.f=2 := by
    rcases hw.chart.tags with a|a
    · rw [hw.k_id] at a
      exact (hw.k.not_gt a.2.1).elim
    exact a.2.2
  have hc := Zeros.profile_index hj.target_mem
  simp only [profile,Zeros.counts,Prod.mk.injEq]
  exact ⟨hw.chart.infty.2,by omega,by omega,by omega⟩

theorem neg_row (h : Canonical (-f)) : profile f=(3,1,1,2) := by
  simpa only [neg_neg,h.row,Node.swapSign] using Node.neg_profile (-f)

def Pop (f : Coeff) := angularTag f=3 ∧ leadingTag f=2 ∧ (Zeros.saddles f).ncard≠0

theorem Pop.from_profile {a b : ℕ} (hf : f∈U) (he : profile f=(3,1,a,b)) (hc : a+b=3) : Pop f := by
  have hi := Zeros.profile_index hf
  simp only [profile,Zeros.counts,Prod.mk.injEq] at he
  exact ⟨he.1,by omega,by omega⟩

theorem Pop.marks (h : Pop f) (hf : f∈U) : (Chart.marks f).ncard=3 := by
  rw [mark_count hf]
  have hi := Zeros.profile_index hf
  obtain ⟨_,ha,hb⟩ := h
  omega

theorem Pop.ready (h : Pop x) : Canonical x ∨ Canonical (-x.val) := by
  have ht := Binest.twins_source x.2
  have hv := anchor_source x.2
  rcases ready_twins x.2.1 ht h.1 h.2.1 (h.marks x.2.1) with hu|hu
  · exact .inl (hu.canonical x.2.1 hv ht)
  exact .inr (hu.canonical ((neg_U _).mpr x.2.1) hv.rev (twins_rev ht))

theorem Pop.same (h : Pop x) (g : Pop y) (he : profile x=profile y) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  rcases h.ready with h|h <;> rcases g.ready with g|g
  · exact Binest.same_component (h.join g)
  · rw [h.row,neg_row g] at he;norm_num at he
  · rw [neg_row h,g.row] at he;norm_num at he
  apply Binest.same_component
  simpa [orient] using orient_joined (true,false) (h.join g)

theorem Pop.reached (h : Pop x) : ConnectedComponents.mk x∈Dual.Tied.subset (-1) := by
  rcases h.ready with ha|ha
  · obtain ⟨y,hy,he,_⟩ := Dual.Tied.concrete (s:= -1) (some (.left,true)) (by norm_num [Dual.sign,Dual.Tied.picture])
    have hh : profile y=(3,1,2,1) := congrArg Prod.fst he
    exact ⟨y,Dual.Tied.covers.mpr ⟨_,hy⟩,(Pop.from_profile y.2.1 hh rfl).same h (hh.trans ha.row.symm)⟩
  obtain ⟨y,hy,he,_⟩ := Dual.Tied.concrete (s:= -1) (some (.right,true)) (by norm_num [Dual.sign,Dual.Tied.picture])
  have hh : profile y=(3,1,1,2) := congrArg Prod.fst he
  exact ⟨y,Dual.Tied.covers.mpr ⟨_,hy⟩,(Pop.from_profile y.2.1 hh rfl).same h (hh.trans (neg_row ha).symm)⟩

end Chambers.Skies