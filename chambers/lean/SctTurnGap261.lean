import SctSigned261

/-! The angular displacement is at most a constant times
the absolute value of radial speed. At the horizontal
axis use the quotient given by the two positive scale
factors, avoiding division by the vertical coordinate. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Variation
open Chambers.Affine
variable (m : Variation) (s : ℝ)

abbrev ℒ := Map.L (m.A s) (m.B s) (m.H s)
abbrev skew := Map.Q (m.A s) (m.B s) (m.H s)
def scaleY (p : Plane) := m.ℒ 0 (m.swap s 0 p)/m.ℒ s p

def shear (d : ℝ) (p : Plane) :=
  let q := m.swap s 0 p
  let y := m.scaleY s p
  (m.K*q.2*(y^2*m.skew s p-m.skew 0 q)+m.D s*y-d)*Affine.sq q/m.density 0 q

variable {m s} {d : ℝ} {p : Plane}

theorem y_id (h : m.Road s) (p : Plane) : p.2=(m.swap s 0 p).2*m.scaleY s p := by
  have he := congrArg Prod.snd (swap_out (s:=s) h.first p)
  rw [scaleY,←mul_div_assoc]
  exact (eq_div_iff (Map.L_pos h.last _).ne').mpr he.symm

theorem shear_id (h : m.Road s) (hp : p≠0) (d : ℝ) :
    let q := m.swap s 0 p
    m.φ 0 d q-m.φ s (m.D s) p=m.shear s d p*m.radial 0 q := by
  let q := m.swap s 0 p
  have hq : q≠0 := swap_ne h.last h.first hp
  have he : m.out 0 q=m.out s p := swap_out h.first p
  have hx : q.1+q.2^2*m.skew 0 q=p.1+p.2^2*m.skew s p := congrArg Prod.fst he
  have hy : p.2=q.2*m.scaleY s p := y_id h p
  have hz : m.density 0 q≠0 := (h.first.pos hq).ne'
  have hn := (sq_pos hq).ne'
  dsimp only [shear,radial,φ]
  change (m.K+1)*(m.out 0 q).1-m.K*q.1+d*q.2-((m.K+1)*(m.out s p).1-m.K*p.1+m.D s*p.2)=
    (m.K*q.2*((m.scaleY s p)^2*m.skew s p-m.skew 0 q)+m.D s*m.scaleY s p-d)*Affine.sq q/m.density 0 q*
    (-q.2*m.density 0 q/Affine.sq q)
  rw [he,hy]
  rw [hy] at hx
  field_simp
  linear_combination -m.K*hx

theorem scalar_cont (h : m.ok s) (hp : p≠0) :
    ContinuousAt (m.skew s) p ∧ ContinuousAt (m.ℒ s) p := by
  have he := (mul_pos (Map.denom h) (sq_pos hp)).ne'
  have hc : ContinuousAt (m.skew s) p := by unfold skew Map.Q Affine.sq at *;fun_prop (disch := assumption)
  refine ⟨hc,?_⟩
  unfold skew at hc
  unfold ℒ Map.L Map.V;fun_prop

theorem shear_cont (h : m.Road s) (hp : p≠0) (d : ℝ) : ContinuousAt (m.shear s d) p := by
  have hv := swap_ne h.last h.first hp
  have hc := (swap_cont h.last h.first).continuousAt (x:=p)
  obtain ⟨h₁,h₂⟩ := scalar_cont h.last hp
  obtain ⟨h₃,h₄⟩ := scalar_cont h.first hv
  have hy : ContinuousAt (m.scaleY s) p := (h₄.comp hc).div h₂ (Map.L_pos h.last _).ne'
  have hd : Continuous (m.density 0) := by unfold density SecWeak.D;fun_prop
  have hx : Continuous Affine.sq := by unfold Affine.sq;fun_prop
  unfold shear
  apply ContinuousAt.div _ (hd.continuousAt.comp hc) (h.first.pos hv).ne'
  fun_prop

theorem radial_scale (hp : p≠0) {r : ℝ} (hr : r≠0) :
    m.radial s (r • p)=r*m.radial s p := by
  have he : Affine.sq (r • p)=r^2*Affine.sq p := by simp [Affine.sq];ring
  unfold radial
  rw [he]
  simp [density,SecWeak.D]
  field_simp [(sq_pos hp).ne']

theorem φ_scale (h : m.ok s) (d r : ℝ) (p : Plane) : m.φ s d (r • p)=r*m.φ s d p := by
  unfold φ
  rw [show m.out s (r • p)=r • m.out s p from Map.map_scale h _ _]
  simp;ring

theorem Road.bound_shear (h : m.Road s) (hd : d≤m.D 0) :
    ∃ M> (0:ℝ), ∀ p : Plane, p≠0 → ∃ b∈Icc 0 M,
      m.φ 0 d (m.swap s 0 p)-m.φ s (m.D s) p=b*m.radial 0 (m.swap s 0 p) := by
  let C := Metric.sphere (0:Plane) 1
  have hc : ContinuousOn (m.shear s d) C := fun p hp =>
    (shear_cont h (by rintro rfl;simp [C] at hp) d).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_sphere (0:Plane) 1).image_of_continuousOn hc).bddAbove
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left ..),fun p hp => ?_⟩
  let q := m.swap s 0 p
  have hq : q≠0 := swap_ne h.last h.first hp
  let r := ‖p‖⁻¹
  have hr : 0<r := inv_pos.mpr (norm_pos_iff.mpr hp)
  have ht : r • p∈C := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)
  let b := m.shear s d (r • p)
  have he : m.φ 0 d q-m.φ s (m.D s) p=b*m.radial 0 q := by
    have hi := shear_id h (smul_ne_zero hr.ne' hp) d
    dsimp only at hi
    rw [swap_scale h.last h.first,φ_scale h.first,φ_scale h.last,radial_scale hq hr.ne'] at hi
    apply mul_left_cancel₀ hr.ne'
    linear_combination hi
  by_cases hy : q.2=0
  · refine ⟨0,⟨le_rfl,zero_le_one.trans (le_max_left ..)⟩,?_⟩
    rw [he,radial,hy];ring
  have hb : b≤M := hM (mem_image_of_mem _ ht)
  refine ⟨b,⟨?_,hb.trans (le_max_right ..)⟩,he⟩
  have hi := h.greater hd p
  have hu : q.2*m.radial 0 q<0 := by
    unfold radial
    rw [←mul_div_assoc]
    exact div_neg_of_neg_of_pos (by linarith only [mul_pos (sq_pos_of_ne_zero hy) (h.first.pos hq)]) (sq_pos hq)
  by_contra! hn
  have he := congrArg (q.2 * ·) he
  change 0≤q.2*(m.φ s (m.D s) p-m.φ 0 d q) at hi
  linarith only [he,hi,mul_pos_of_neg_of_neg hn hu]

open Motion (twist twist_vel shear_turn)
open Node.Elliptic Wheel
theorem Road.strict (h : m.Road s) (hd : d≤m.D 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p, p≠0 → vel (twist (m.model 0 d) t) (m.swap s 0 p)≠0 →
      0<wedge (vel (twist (m.model 0 d) t) (m.swap s 0 p))
        (fderiv ℝ (m.swap s 0) p (vel (m.model s (m.D s)) p)) := by
  obtain ⟨M,hM,hw⟩ := h.bound_shear hd
  filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds (inv_pos.mpr hM)).filter_mono
    nhdsWithin_le_nhds] with t ht hsmall p hp hn
  have ht : 0<t := ht
  let q := m.swap s 0 p
  have hq : q≠0 := swap_ne h.last h.first hp
  obtain ⟨b,hb,he⟩ := hw p hp
  have ht' : t*b<1 := (mul_le_mul_of_nonneg_left hb.2 ht.le).trans_lt
    ((mul_lt_mul_of_pos_right hsmall hM).trans_eq (inv_mul_cancel₀ hM.ne'))
  have hi : 0<m.ratio s 0 p := div_pos (Map.factor_pos h.last hp) (Map.factor_pos h.first hq)
  have ho : vel (m.model 0 d) q≠0 := by
    intro hv
    apply hn
    change vel (twist (m.model 0 d) t) q=0
    simp [twist_vel,hv,act_zero]
  let u := m.radial 0 q
  let v := 1-m.φ 0 d q
  have hx : vel (m.model 0 d) q=u • q+v • perp q := expansion h.first hq d
  have hy : 1-m.φ s (m.D s) p=v+b*u := by
    change m.φ 0 d q-m.φ s (m.D s) p=b*u at he
    unfold v;linarith only [he]
  rw [transported h hp,hy,wedge_scale₂]
  apply mul_pos hi
  change 0<wedge (vel (twist (m.model 0 d) t) q) (u • q+(v+b*u) • perp q)
  rw [twist_vel,hx]
  exact shear_turn ht hb.1 ht' hq (hx ▸ ho)

end Chambers.SecWeak.Contact.Variation
