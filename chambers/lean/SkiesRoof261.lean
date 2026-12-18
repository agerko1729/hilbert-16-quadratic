import SkiesRoom261

/-! A terminal region with a nonfocal eastern mark. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies
variable {w z : Data}
def floorV (k A : ℝ) := 4*(k+1)^2*A/(k-1)^2
def Large (w : Data) := floorV w.k w.A<w.v
def EndWest (w : Data) := w.Roots ∧ w.Large ∧ w.d=0

theorem floor_high {k A : ℝ} (hk : 1<k) (ha : 0<A) : A<floorV k A := by
  have ht := sub_pos.mpr hk
  apply (lt_div_iff₀ (sq_pos_of_pos ht)).mpr
  linarith only [mul_pos ha (show 0<4*(k+1)^2-(k-1)^2 by nlinarith only [hk,sq_nonneg k])]

theorem Roots.large_sign (h : w.Roots) (hg : w.Large) (hd : w.d≤0) :
    0<w.U₂ w.v ∧ 4*det w.f w.r≤(tr w.f w.r)^2 := by
  have hk := h.posK
  have hv := h.v
  have ha := h.posA
  have hp := sub_pos.mpr ((floor_high h.k ha).trans hg)
  let s := w.A+w.v
  have hs := add_pos ha hv
  let x := (w.k+1)*(w.v-w.A)
  have hx : 0<x := mul_pos (by linarith) hp
  have hu : s*x≤w.U₂ w.v := by
    rw [Etrace];rw [Wtrace] at hd
    unfold Wlimit Elimit s x at *
    linarith only [hd,mul_pos (mul_pos hk (add_pos h.posB h.hC)) hs]
  have ht : 0<w.U₂ w.v := (mul_pos hs hx).trans_le hu
  refine ⟨ht,le_of_mul_le_mul_left ?_ (sq_pos_of_pos hv)⟩
  have h₁ : 4*w.k*s^2≤x^2 := by
    have hy := mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos (sub_pos.mpr h.k))).mp hg) hv
    have he := pow_le_pow_left₀ hv.le (le_add_of_nonneg_left ha.le : w.v≤w.A+w.v) 2
    unfold x s
    linarith only [hy,mul_le_mul_of_nonneg_left he (sq_nonneg (w.k-1))]
  have h₂ : w.shapeR≤w.k*s^4 := by
    change w.k*w.v*s*(w.B+w.v)*(w.C+w.v)≤_
    rw [show w.k*s^4=w.k*s*s*s*s by ring]
    have he : 0<s := hs
    have hb : 0<w.B+w.v := add_pos h.posB hv
    have hc : 0<w.C+w.v := add_pos h.hC hv
    gcongr
    all_goals unfold s;linarith only [ha,h.hA,h.hB]
  have hh := pow_le_pow_left₀ (mul_pos hs hx).le hu 2
  change (s*x)^2≤(w.U₂ w.v)^2 at hh
  rw [←h.tv] at hh
  linarith only [hh,h.dr,h₂,mul_le_mul_of_nonneg_left h₁ (sq_nonneg s)]

theorem Roots.large_wall (h : w.Roots) (hg : w.Large) (ha : w.Left) :
    w.target∈TraceWall.locus (-1) 1 := by
  obtain ⟨hp,hr⟩ := h.large_sign hg (h.left_needs ha).2
  exact h.west_safe ha hp.le (fun _ hN=>hr.not_gt hN.focus)

theorem Roots.to_west (h : w.Roots) (hg : w.Large) (ha : w.Left) : ∃u,u.EndWest ∧ w.DualPath u := by
  have hp := (h.left_needs ha).2
  refine ⟨w.skew (-w.d),⟨h.turn _,hg,add_neg_cancel _⟩,h.skew_arc (neg_nonneg.mpr hp) ?_⟩
  intro x hx
  exact (h.turn x).large_wall hg (h.skew_left ha hx.1 (by linarith only [hx.2]))

def roofLine (w z : Data) (t : ℝ) : Data :=
  let k := hubMix w.k z.k t
  let A := hubMix w.A z.A t
  ⟨k,A,hubMix w.B z.B t,hubMix w.C z.C t,
    floorV k A+hubMix (w.v-floorV w.k w.A) (z.v-floorV z.k z.A) t,0⟩

theorem EndWest.join (h : w.EndWest) (g : z.EndWest) : w.DualPath z := by
  have hr (t : ℝ) (ht : t∈Icc 0 1) : (roofLine w z t).EndWest := by
    let a := roofLine w z t
    have hk : 1<a.k := by
      dsimp [a,roofLine,hubMix];linarith only [Drift.Good.mix (sub_pos.mpr h.1.k) (sub_pos.mpr g.1.k) ht]
    have hm : a.Large := lt_add_of_pos_right _ (Drift.Good.mix (sub_pos.mpr h.2.1) (sub_pos.mpr g.2.1) ht)
    have ha : 0<a.A := Drift.Good.mix h.1.posA g.1.posA ht
    refine ⟨⟨hk,?_,?_,Drift.Good.mix h.1.hC g.1.hC ht,ha.trans ((floor_high hk ha).trans hm)⟩,hm,rfl⟩
    · dsimp [roofLine,hubMix];linarith only [Drift.Good.mix (sub_pos.mpr h.1.hA) (sub_pos.mpr g.1.hA) ht]
    dsimp [roofLine,hubMix];linarith only [Drift.Good.mix (sub_pos.mpr h.1.hB) (sub_pos.mpr g.1.hB) ht]
  have hc (t : ℝ) (ht : t∈Icc 0 1) : Smooth (roofLine w z) t := by
    have he := (sq_pos_of_pos (sub_pos.mpr (hr _ ht).1.k)).ne'
    dsimp [roofLine,hubMix] at he
    constructor <;> dsimp [roofLine,floorV,hubMix] <;> fun_prop (disch := assumption)
  have hu (t : ℝ) (ht : t∈Icc 0 1) := (hr _ ht).1.large_wall (hr _ ht).2.1 ((hr _ ht).1.weak_west (hr _ ht).2.2)
  have hw : roofLine w z 0=w := by simp [roofLine,hubMix];rw [←h.2.2]
  have hz : roofLine w z 1=z := by simp [roofLine,hubMix];rw [←g.2.2]
  have hj := arc zero_le_one hc (fun t ht=>(hr _ ht).1) hu
  rwa [hw,hz] at hj
end Chambers.Trine.Data