import TrineCenter261

/-! The affine sweep and its spherical closure lie on the
correct side of both transverse cuts. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {M : Set Space} {K : Set Plane} {q : Space} {p : Plane}

theorem region_disk (K : Set Plane) : closure (region K) ⊆ disk :=
  closure_minimal inter_subset_left disk_compact.isClosed

theorem region_affine (hq : q ∈ closure (region K)) (hv : 0 < q.2) : affine q ∈ closure (inner K) := by
  apply mem_closure_iff_nhds.mpr
  intro A hA
  obtain ⟨u,hu,_,_,hp⟩ := mem_closure_iff_nhds.mp hq _ ((chart_cont hv).preimage_mem_nhds hA)
  exact ⟨_,hu,hp⟩

theorem Framed.line {a b d : ℝ} (h : Framed f K M) (hd : 0 < d)
    (hs : ∀ q ∈ M, 0<a*q.1.1+b*q.1.2+d*q.2) :
    (∀ p ∈ K ∪ inner K, 0 < a*p.1+b*p.2+d) ∧
    (∀ q ∈ closure (region K), 0 < a*q.1.1+b*q.1.2+d*q.2) := by
  have he (q : Space) (hw : q.2 ≠ 0) :
      a*q.1.1+b*q.1.2+d*q.2 = q.2*(a*(affine q).1+b*(affine q).2+d) := by unfold affine;field_simp
  have hK (p : Plane) (hp : p ∈ K) : 0 < a*p.1+b*p.2+d := by
    obtain ⟨q,hq,hw,rfl⟩ := h.witness _ hp
    exact pos_of_mul_pos_right (he q hw.ne' ▸ hs q hq) hw.le
  have hE (p : Plane) (hp : p ≠ 0) (hr : ¬ reaches K p) : 0 < a*p.1+b*p.2 := by
    obtain ⟨t,ht,hq⟩ := h.escape _ hp hr
    have hh := hs _ hq
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,add_zero] at hh
    exact pos_of_mul_pos_right (by linarith only [hh]) ht.le
  have hi (p : Plane) (hp : p ∈ inner K) : 0 < a*p.1+b*p.2+d := by
    by_cases he : p = 0
    · simpa [he] using hd
    by_cases hr : reaches K p
    swap
    · exact add_pos (hE _ he hr) hd
    obtain ⟨s,hs',hh⟩ := hr
    have ht : 1 < s := lt_of_not_ge fun he => hp s ⟨hs'.le,he⟩ hh
    have hh' := hK _ hh
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh'
    apply pos_of_mul_pos_right _ hs'.le
    linarith only [hh',mul_pos (sub_pos.mpr ht) hd]
  refine ⟨fun p hp => hp.elim (hK _) (hi _),?_⟩
  intro q hq
  have hm := region_disk _ hq
  rcases hm.2.eq_or_lt with hw|hw
  · have hv : q.1 ≠ 0 := by intro he; simp [he,←hw,disk] at hm
    simpa [←hw] using hE q.1 hv (h.toSweep.uncapped hq hw.symm)
  rw [he q hw.ne']
  rcases h.toSweep.closure_cases (region_affine hq hw) with ht|ht
  · exact mul_pos hw (hi _ ht)
  exact mul_pos hw (hK _ ht.1)

end Chambers.Wheel

namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
variable (w : Data) {q : Space} {p : Plane} {K : Set Plane}

structure Guard (K : Set Plane) : Prop extends Sweep w.center K where
  near : ∀ p ∈ K ∪ inner K, 0 < w.Y p ∧ 0 < w.line₂ p
  far : ∀ q ∈ closure (region K), 0 < w.highY q ∧ 0 < w.highL q

theorem highZ_nonneg (hy : 0 < w.highY q) (hw : 0 ≤ q.2) : 0 ≤ w.highZ q := div_nonneg hw hy.le

variable {w}
theorem Good.guard (h : w.Good) {T : Set Space} (ht : Ribbon w.f w.r T) : ∃ K, w.Guard K := by
  obtain ⟨K,hK⟩ := ht.frame w.frame w.base h.hand
  have hy := one_div_pos.mpr h.v
  have hL : 0 < w.v+w.B+w.C+w.B*w.C/w.v :=
    add_pos (add_pos (add_pos h.v h.posB) h.hC) (div_pos (mul_pos h.posB h.hC) h.v)
  obtain ⟨hy₁,hy₂⟩ := hK.line (a:=0) (b:=1) hy (by
    rintro q ⟨v,hv,rfl⟩
    have he : 0 < w.highY (extFrame M w.shift v) := by rw [w.heY];exact (h.lower ht hv).1
    unfold highY at he; simp only [div_eq_mul_inv] at he ⊢;linarith only [he])
  obtain ⟨hL₁,hL₂⟩ := hK.line (a:=1) (b:=w.B*w.C) hL (by
    rintro q ⟨v,hv,rfl⟩
    have he : 0 < w.highL (extFrame M w.shift v) := by
      rw [w.heL _ (h.lower ht hv).1.ne']
      exact mul_pos (h.lower ht hv).1 (by linarith only [h.above ht hv])
    unfold highL highY at he; simp only [div_eq_mul_inv] at he ⊢;linarith only [he])
  refine ⟨K,hK.toSweep,?_,?_⟩
  · intro p hp
    unfold line₂ Y;simp only [div_eq_mul_inv] at hy₁ hL₁ ⊢;constructor <;> linarith only [hy₁ _ hp,hL₁ _ hp]
  intro q hq
  unfold highL highY;simp only [div_eq_mul_inv] at hy₂ hL₂ ⊢;constructor <;> linarith only [hy₂ _ hq,hL₂ _ hq]

theorem Good.angle_side (h : w.Good) (hy : 0 < w.highY q) (hl : 0 < w.highL q)
    (hw : 0 ≤ q.2) : -(w.highZ q+w.C) ≤ w.highU q := by
  have hz := w.highZ_nonneg hy hw
  have ha := h.bounds.positive hz
  have he : w.highU q*w.H (w.highZ q) + w.S (w.highZ q) = w.highL q/w.highY q := by
    rw [highU,div_mul_cancel₀ _ ha.ne'];unfold highL S highZ;field_simp;ring
  apply le_of_mul_le_mul_right _ ha
  have hb : w.S (w.highZ q) ≤ w.H (w.highZ q)*(w.highZ q+w.C) :=
    mul_le_mul_of_nonneg_right (h.bounds.scale hz).2.1.le (add_nonneg hz h.hC.le)
  linarith only [he,hb,div_pos hl hy]

theorem Guard.side (hg : w.Guard K) (h : w.Good) (hp : p ∈ K ∪ inner K) :
    -(w.pz p+w.C) ≤ w.pu p := by
  have hv := hg.near p hp
  have he : affine (p,1)=p := by simp [affine]
  have hy : 0 < w.highY (p,1) := hv.1
  have hl : 0 < w.highL (p,1) := by rw [w.affineL one_ne_zero,he,one_mul];exact hv.2
  have ha := h.angle_side hy hl zero_le_one
  rwa [w.affineZ one_ne_zero,w.affineU one_ne_zero,he] at ha

end Chambers.Trine.Data