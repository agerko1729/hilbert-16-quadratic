import Glide261

/-! The residual line cannot be reached from its forbidden side
at a saddle endpoint. The proof uses the projected ordinate. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine Lift Limit
variable {g : Coeff} {p : Plane} {q : Space} {z : ℝ → Space} {e : ℝ} (r : Rail g)

theorem below_limit {u : ℝ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a))
    (hd : ∀ᶠ t in atTop, 0 < deriv u t) : ∀ᶠ t in atTop, u t < a := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp hd
  have hm : StrictMonoOn u (Ici b) := strictMonoOn_of_deriv_pos (convex_Ici b)
    (fun t ht => (differentiableAt_of_deriv_ne_zero (hb t ht).ne').continuousAt.continuousWithinAt)
    (fun t ht => hb t (interior_subset ht))
  filter_upwards [eventually_ge_atTop b] with t ht
  have he : b ≤ t+1 := ht.trans (lt_add_one _).le
  have he' : u (t+1) ≤ a := ge_of_tendsto h ((eventually_gt_atTop (t+1)).mono
    fun s hs => (hm he (he.trans hs.le) hs).le)
  exact (hm ht he (lt_add_one _)).trans_le he'

theorem falls_rate (ht : 0 < e*r.m*p.1) (hl : r.L p < 0) (hs : 0 < spin g p)
    (hb : 0 < e*r.m ∨ 0 ≤ r.S p) : e*r.U p < 0 := by
  have hu : 0 < e*r.m*r.V p := Node.Pair.Patch.sign_cross (k:=p.1) (by rwa [mul_comm]) (r.Xsign hs hl.le)
  rcases mul_pos_iff.mp ht with ⟨he,hp⟩|⟨he,hp⟩
  · have hd := mul_neg_of_pos_of_neg he (r.Usign hs hl hp.le)
    apply neg_of_mul_neg_left _ (sq_nonneg r.m)
    linarith only [hd]
  have hh := hb.resolve_left he.not_gt
  have hv : e*p.2 ≤ 0 := by
    have hv := mul_nonpos_of_nonpos_of_nonneg he.le hh
    apply nonpos_of_mul_nonpos_left _ (sq_pos_of_ne_zero r.skew)
    unfold S at hv; linarith only [hv]
  have hv' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr r.scale.le) hv) hl.le
  unfold Rail.U; rw [r.field]; unfold V at hu; unfold L S at hv'
  linarith only [hv',hu]

theorem dfst {t : ℝ} {w : ℝ → Plane} (hd : HasDerivAt w p t) :
    HasDerivAt (fun x => (w x).1) p.1 t := hd.fst

theorem dsnd {t : ℝ} {w : ℝ → Plane} (hd : HasDerivAt w p t) :
    HasDerivAt (fun x => (w x).2) p.2 t := hd.snd

theorem projected_rate {t : ℝ} {w : ℝ → Plane}
    (hd : HasDerivAt w (e • vel g (w t)) t) (hl : r.L (w t) ≤ 0) :
    HasDerivAt (r.W ∘ w) (-e*r.b*r.m*spin g (w t)/(r.b-r.L (w t))^2) t := by
  have ha := (dsnd hd).const_mul r.m
  have hb := ((dfst hd).add_const r.b).sub ha
  have hh := (ha.const_mul r.b).div ((hasDerivAt_const t r.b).sub hb) (r.den hl).ne'
  exact hh.congr_deriv (by simp [spin,wedge,L,S]; ring)

theorem not_finite (hr : Rotor g) (h : Glide g e z) (he : Tendsto z atTop (𝓝 q))
    (hb : ∀ᶠ t in atTop, z t ∈ r.Bad e)
    (hw : 0 < q.2) (hv : vel g (affine q) = 0) (hs : det g (affine q) < 0) : False := by
  let p := affine q
  let a := affine ∘ z
  have hL : r.L p = 0 := r.knots _ hv hs
  have hA : Tendsto a atTop (𝓝 p) := (chart_cont hw).tendsto.comp he
  have hW := (continuous_snd.tendsto q).comp he
  have hx : ∀ᶠ t in atTop, 0 < (z t).2 ∧ 0 < e*r.m*(a t).1 ∧ r.L (a t) < 0 ∧ 0 < spin g (a t) := by
    filter_upwards [hb,hW.eventually (eventually_gt_nhds hw)] with t ht hw
    change 0 < (z t).2 at hw
    obtain ⟨ht,hl⟩ := ht
    rw [r.affH hw.ne'] at hl
    have hv := h.turns t
    rw [crossH hw.ne'] at hv
    exact ⟨hw,by unfold a affine; simp only [comp_apply,←mul_div_assoc]; exact div_pos ht hw,
      neg_of_mul_neg_right hl hw.le,pos_of_mul_pos_right hv (pow_pos hw 3).le⟩
  by_cases hd : 0 < e*r.m ∨ 0 < r.S p
  · have hf : ∀ᶠ t in atTop, 0 < e*r.m ∨ 0 ≤ r.S (a t) := by
      rcases hd with hd|hd
      · exact Eventually.of_forall fun _ => .inl hd
      exact (((r.contS.tendsto _).comp hA).eventually (eventually_gt_nhds hd)).mono fun _ h => .inr h.le
    have hn := ((r.contL.tendsto _).comp hA).neg
    rw [hL,neg_zero] at hn
    have hh : ∀ᶠ t in atTop, 0 < deriv (fun u => -r.L (a u)) t := by
      filter_upwards [hf,hx] with t ht h'
      obtain ⟨hw,hx,hl,hs⟩ := h'
      have hd : HasDerivAt a ((e*(z t).2) • vel g (a t)) t := h.affine_rate hw.ne'
      have he : HasDerivAt (fun u => -r.L (a u)) (-(z t).2*(e*r.U (a t))) t :=
        ((((dfst hd).add_const r.b).sub ((dsnd hd).const_mul r.m)).neg).congr_deriv (by simp [Rail.U]; ring)
      rw [he.deriv]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hw) (r.falls_rate hx hl hs ht)
    obtain ⟨t,ht,hh⟩ := (hx.and (below_limit hn hh)).exists
    exact ht.2.2.1.not_gt (neg_neg_iff_pos.mp hh)
  push Not at hd
  have hne := hd.1.lt_of_ne (mul_ne_zero h.ne r.skew)
  have ht := ((r.contW hL.le).tendsto.comp hA)
  rw [r.Wline hL] at ht
  have hu : ∀ᶠ t in atTop, 0 < deriv (r.W ∘ a) t := by
    filter_upwards [hx] with t ht
    obtain ⟨hw,_,hl,hs⟩ := ht
    rw [(r.projected_rate (w:=a) (h.affine_rate hw.ne') hl.le).deriv]
    apply div_pos _ (sq_pos_of_pos (r.den hl.le))
    rw [show -(e*(z t).2)*r.b*r.m=-(e*r.m)*((z t).2*r.b) by ring]
    exact mul_pos (mul_pos (neg_pos.mpr hne) (mul_pos hw r.width)) hs
  obtain ⟨t,⟨_,hx,hl,hs⟩,ht,hv⟩ := (hx.and ((below_limit ht hu).and (ht.eventually (r.lower hL hv hs hd.2)))).exists
  obtain ⟨s,hs',he⟩ := r.projected hl
  have ha : (a t).1 < 0 := neg_of_mul_pos_right hx hd.1
  have h₀ : a t ≠ 0 := fun hh => ha.ne (congrArg Prod.fst hh)
  have hu : 0 < spin g (r.line (r.W (a t))) := he.symm ▸ hr.inner h₀ hs.le hs'
  have hh : (r.line (r.W (a t))).1 < 0 := by rw [he]; exact mul_neg_of_pos_of_neg hs'.1 ha
  exact (neg_of_mul_pos_right (r.Xsign hu (r.lineL _).le) hh.le).not_gt (hv ht)

end Chambers.Wheel.Rail