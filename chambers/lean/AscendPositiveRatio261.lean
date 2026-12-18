/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.DefiniteSink
import FourCycles.SinkExclusion
import FourCycles.NeutralChart
import FourCycles.RegularNests
import FourCycles.OrderedFour
import FourCycles.CoefficientLimits

/-!
Smaller direction at positive leading degree and saddle direction
at leading degree zero.
We adapt the multiplier transport of NeutralChart and the high-index
argument of DefiniteSink to one specified physical orbit. The equality
q=1/3 is treated directly. Source for the upstream comparisons is
agerko1729/hilbert-16-quadratic at
6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
-/

noncomputable section
namespace ChamberInputs
open Set FourCycles FourCycles.Saddle

private theorem reversed_graph {F : Field} {p : DoubleParams}
    (e : Conjugacy F p.field) (hp : p.regular)
    (he : ∀ z, p.field.trace (e.map z) = e.scale*F.trace z) (hs : e.scale < 0)
    {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (h : ReturnAt F Γ P r) (hn : deriv P r ≤ 1)
    {m : Plane} (hm : Surrounds Γ m) (hm' : F.eval m = 0) (hy : 0 < (e.map m).2) :
    ∃ g : p.Graph (e.map m).2, g.confined ∧ 0 ≤ g.exponent := by
  obtain ⟨T,hT,z,hz,hper,hr,hno,hM⟩ := h.multiplier
  let A := fun t => F.trace (z t)
  have hA : (∫ t in 0..T, A t) ≤ 0 := by
    rw [hM,←Real.exp_zero,Real.exp_le_exp] at hn
    exact hn
  have hB : 0 ≤ (∫ t in 0..(-T), A t) := by
    have hf : Function.Periodic A T := fun t => congrArg F.trace (hper t)
    have hh := hf.intervalIntegral_add_eq (-T) 0
    rw [neg_add_cancel,zero_add] at hh
    rw [intervalIntegral.integral_symm,hh]
    exact neg_nonneg.mpr hA
  let S := -(T/e.scale)
  have hS : 0 < S := neg_pos.mpr (div_neg_of_pos_of_neg hT hs)
  have heq : e.scale*S = -T := by unfold S;rw [mul_neg,mul_div_cancel₀ _ e.nz]
  let w := fun t => e.map (z (e.scale*t))
  have hw (s : ℝ) : w (s/e.scale) = e.map (z s) := by
    dsimp only [w]; rw [mul_div_cancel₀ _ e.nz]
  have hpr : Function.Periodic w S := by
    intro t
    simp only [w,mul_add,heq,hper.neg _]
  have hfirst (t : ℝ) (ht : t ∈ Ioo 0 S) : w t ≠ w 0 := by
    intro he'
    have hzt : z (e.scale*t) = z 0 := by simpa using e.map.injective he'
    have hl := mul_lt_mul_of_neg_left ht.2 hs
    have hu := mul_neg_of_neg_of_pos hs ht.1
    exact hno (e.scale*t+T) ⟨by linarith only [heq,hl],by linarith only [hu]⟩
      ((hper _).trans hzt)
  have hmove : ∃ t u, w t ≠ w u := ⟨S/2,0,hfirst _ ⟨by linarith,by linarith⟩⟩
  let L : Loop p.field := ⟨w,e.solution hz,hmove,S,hS,hpr⟩
  have hL : range L.z = e.map '' Γ := by
    rw [←hr]
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩;exact ⟨_,mem_range_self _,rfl⟩
    · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩;exact ⟨_,hw u⟩
  obtain ⟨s,g,hg,hI⟩ := p.graph_of_upper_confined hp L hy
    (hL.symm ▸ Conjugacy.surrounds_map _ hm) (e.equilibrium hm')
  refine ⟨g,hg,?_⟩
  rw [hI,DoubleParams.span_integral_eq s hfirst]
  change 0 ≤ (∫ t in 0..S, p.field.trace (w t))
  have hid : (∫ t in 0..S, p.field.trace (w t)) = ∫ t in 0..(e.scale*S), A t := by
    simp only [w,he,intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul,mul_zero] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := S) A e.scale
  rw [hid,heq]
  exact hB

private theorem third_station {p : Params} (hq : p.q = 1/3) (ha : p.A = 2)
    {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (he : height p l = height p n) : test p (Jd p) l n (D p l n) = 0 := by
  have hk : p.k = 2/3 := by rw [Params.k,hq];norm_num
  have hn : 0 < n := by linarith
  have cube {y : ℝ} (hy : 0 < y) : (S p y)^3 = y^2 := by
    rw [S,←Real.rpow_mul_natCast hy.le,hk]
    norm_num
  have eqn {y : ℝ} (hy : 0 < y) : F p y = -3/(2*(J p y)^2) := by
    have hpos := S_pos p hy
    rw [F,K,J,hk,hq,ha]
    field_simp
    rw [cube hy]
    ring
  have rate {y : ℝ} (hy : 0 < y) (hA : y ≠ p.A) :
      Jd p y / heightD p y = -(J p y)^3/3 := by
    have hpos := S_pos p hy
    rw [Jd,heightD,J,hk,hq,ha] at *
    field_simp
    rw [cube hy]
    ring
  rw [height_eq p (by linarith)] at he
  have hf : F p l = F p n := by linarith only [he]
  rw [eqn hl,eqn hn] at hf
  have hJl : 0 < J p l := div_pos (S_pos p hl) (by linarith)
  have hJn : 0 < J p n := div_pos (S_pos p hn) (by linarith)
  have heq : J p n = J p l := by
    field_simp at hf
    nlinarith only [hJl,hJn,hf]
  have hd : D p l n = 0 := by rw [D,heq,sub_self,zero_div]
  rw [hd,test,zero_mul,zero_mul,sub_zero,sub_zero,rate hn hAn.ne',rate hl hlA.ne,heq,sub_self]

/-- The high-index restriction on one nonrepeller, including the boundary. -/
theorem third_sink {p : Params} (h : SinkRange p) (hq : 1/3 ≤ p.q)
    {s : Flights p} (hs : s.e.duration ≤ s.i.duration) : p.q < 1/2 ∧ 2 < p.A := by
  rcases hq.lt_or_eq with hbig|hthird
  · exact h.high hbig hs
  have hk : p.k = 2/3 := by rw [Params.k,←hthird];norm_num
  refine ⟨by linarith only [hthird],?_⟩
  by_contra! ha
  obtain ⟨l,n,hl,hlA,hAn,he,hw,hv⟩ := h.witness hs
  have hd : test p (Jd p) l n (D p l n) ≤ 0 := by
    rcases ha.lt_or_eq with hA|hA
    · have hh : p.p < p.k := by
        rw [hk]
        exact (div_lt_iff₀ (by linarith [h.A])).mpr (by linarith only [hA])
      have ht := D_pos h.regular hl hlA hAn he hk.ge hh.le (.inr hh)
      exact (D_high h.regular h.k hl hlA hAn he ht hk.le).le
    exact (third_station hthird.symm hA hl hlA hAn he).le
  have ht := mul_neg_of_pos_of_neg h.α (T_drop h.regular h.k hl hlA hAn).2
  have hu := mul_nonpos_of_nonneg_of_nonpos h.β_pos.le hd
  linarith only [hv,hu,ht,h.slope_difference hl hlA hAn he hw]

open FourCycles.Oblique
/-- In the smaller-saddle chart even one neutral or attracting
orbit around a strong sink with nonnegative second residue forces
the complete strict range, including q<1/3. -/
theorem smaller_sink {p : Params} (h : Definite.Small p) (ha : 0 < p.α) (hb : 0 ≤ p.β)
    {m : Plane} (hm : p.field.attractingFocus m) (hm' : 0 < m.2)
    {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (hΓ : Surrounds Γ m) (hP : ReturnAt p.field Γ P r)
    (hn : deriv P r ≤ 1) : p.admissible := by
  have hupp := Confinement.upper_orbit hP.periodic hΓ hm.1.1 hm'
  obtain ⟨L,_,d,he⟩ := flights_of_return h.range hupp hP
  let s := d.paired h.range
  have hs : s.e.duration ≤ s.i.duration := by
    rw [he,←Real.exp_zero,Real.exp_le_exp,sub_nonpos] at hn
    exact hn
  have hg := s.gap_of_short h.range (by linarith [h.q]) h.k ha hs
  have hβ := h.beta_gt ha hb hg
  have hk : SinkRange p := ⟨h.A,h.q,h.k,ha,h.θ,hβ⟩
  have hr : p.q < 1/3 := by
    by_contra! hq
    obtain ⟨hq',hA⟩ := third_sink hk hq hs
    have hp : 2/3 < p.p := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    have hp' : p.p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have ht : p.pStar < p.p := by unfold Params.pStar Params.k;linarith
    have hl : p.f p.p < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sub_pos.mpr hp') (by unfold Params.k;linarith)) h.k
    have hu : chartRange p (1/2) :=
      ⟨h.A,⟨h.q,hq',h.C.ne,h.θ⟩,ha,hβ,ht,hl.trans (div_pos h.θ (h.θ.trans hβ))⟩
    have hQ : 3/2 < Q p (plus p) := by
      have hh := h.direction_high.2
      rw [mixed,show σ p (plus p) = 1 from ite_eq_right h.cplus.not_gt,one_mul] at hh
      apply lt_of_mul_lt_mul_left _ h.q.le
      linarith only [hh,hq']
    obtain ⟨u,rfl,_⟩ := lower_of_data_wide hu h.roots.2 h.cplus hQ h.direction_high.2
    have hB := u.b_pos hg
    let v := u.params hB
    let e := u.change hB
    have hneg : e.scale < 0 := by
      rw [u.change_scale hB]
      exact inv_lt_zero.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos u.hB) (u.small_pos hB))
    have h₀ := (u.mark_location hB hm hm').1
    obtain ⟨hL,hU,hV,_⟩ := u.residues hB
    have hqv : 1 < v.q := by rw [u.q_eq hB];linarith [u.a_gt]
    have hj : 2*(v.q-2)/5 ≤ DoubleParams.Node.j v := by
      rw [u.q_eq hB,u.j_eq hB];exact (u.b_large hg hq).le
    have hv := u.regular hB
    obtain ⟨g,hg',hex⟩ := reversed_graph e hv (u.change_trace hB) hneg
      hP hn hΓ hm.1.1 (zero_lt_one.trans h₀)
    apply hex.not_gt
    apply g.exponent_neg hv.1
    · intro c hc
      exact DoubleParams.Node.low_attracts v hv hqv hU hV (u.delta_pos hB).le hj hg' h₀ hc
    · intro c hc
      exact DoubleParams.Node.high_attracts v hv hqv hL hU hV hc
  exact ⟨h.A,⟨h.q,hr,h.C.ne,h.θ⟩,hk.strict hs hr⟩

/-- The two further residue bounds for the first side of this chart. -/
theorem smaller_residues {p : Params} (h : Definite.Small p) (ha : 0 < p.α) (hb : 0 ≤ p.β)
    {m : Plane} (hm : p.field.attractingFocus m) (hm' : 0 < m.2)
    {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (hΓ : Surrounds Γ m) (hP : ReturnAt p.field Γ P r)
    (hn : deriv P r ≤ 1) :
    (1+p.A)*125*p.k*p.θ/32 < p.β ∧ p.α < p.A*(p.β-p.θ) := by
  have hp := smaller_sink h ha hb hm hm' hΓ hP hn
  have hupp := Confinement.upper_orbit hP.periodic hΓ hm.1.1 hm'
  obtain ⟨L,_,d,he⟩ := flights_of_return h.range hupp hP
  let s := d.paired h.range
  have hs : s.e.duration ≤ s.i.duration := by
    rw [he,←Real.exp_zero,Real.exp_le_exp,sub_nonpos] at hn
    exact hn
  have hg := s.gap_of_short h.range (by linarith [h.q]) h.k ha hs
  refine ⟨beta_of_gap hp hg,?_⟩
  obtain ⟨l,n,hl,hlA,hAn,hn',hw⟩ := hg
  obtain ⟨hm₀,hfm,hf⟩ := Oblique.Paired.mean_bounds p hp hl hlA hAn hn'
  have ha' := div_pos ha h.A
  let F := Oblique.Paired.mean p p.f l n
  have hf₀ : 0 < F := pos_of_mul_pos_right
    ((add_pos h.θ (mul_pos ha' hm₀)).trans_le hw) hb
  have hb' : p.θ < (p.β-p.α/p.A)*F := by
    unfold F
    linarith only [hw,mul_lt_mul_of_pos_left hfm ha']
  have hpos := pos_of_mul_pos_left (h.θ.trans hb') hf₀.le
  have hlt : F < 1 := by
    apply lt_of_mul_lt_mul_left (a := p.k) _ h.k.le
    have he := Oblique.Paired.D_limit hp
    have hh := mul_lt_mul_of_pos_left he (sub_pos.mpr (hAn.trans hn'))
    have hk := p.k_gt hp.2.1.2.1
    unfold F
    linarith only [hh,hk,hf,hl,hlA]
  have hv := mul_lt_mul_of_pos_left hlt hpos
  rw [mul_comm p.A,←div_lt_iff₀ h.A]
  linarith only [hv,hb']

/-- For positive C, test a single physical upper return at a sink.
The larger oblique direction needs to be regular only in the
potential high-index gap range. No assumption of two cycles is made. -/
theorem indefinite_sink {p : Params} (hp : p.indefinite)
    (hne : 1/3 ≤ p.q → p.q < 1/2 → 2 < p.A → p.nonexceptional)
    {m : Plane} (hm : p.field.attractingFocus m) (hy : 0 < m.2)
    {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (hΓ : Γ ∈ p.field.nest m)
    (hP : ReturnAt p.field Γ P r) (hn : deriv P r ≤ 1) :
    p.admissible ∧ (1+p.A)*125*p.k*p.θ/32 < p.β := by
  have hreg := p.saddleRange_of_positive hp.1 hp.2.2.1 hp.2.2.2
  have ha : 0 < p.α := by
    rcases Params.sign_of_upper_mark hreg hy ⟨Γ,hΓ⟩ with ⟨_,ha⟩|⟨he,_⟩|⟨he,_⟩
    · exact ha
    · exact (hm.2.ne he).elim
    exact (hm.2.not_gt he).elim
  have hupp := Confinement.upper_orbit hP.periodic hΓ.2.2 hm.1.1 hy
  obtain ⟨L,_,d,he⟩ := flights_of_return hreg hupp hP
  let s := d.paired hreg
  have hs : s.e.duration ≤ s.i.duration := by
    rw [he,←Real.exp_zero,Real.exp_le_exp,sub_nonpos] at hn
    exact hn
  have hb : p.θ < p.β := lt_of_not_ge fun h => hs.not_gt (s.duration_order hp ha h)
  have hk := Saddle.k_pos p hp
  have H : SinkRange p := ⟨hp.1,hp.2.2.1,hk,ha,Saddle.theta_pos p hp,hb⟩
  have hg := s.gap_of_short hreg H.index hk ha hs
  have hl : p.q < 1/3 := by
    by_contra! hq
    obtain ⟨hq',hA⟩ := third_sink H hq hs
    have hc := high_range hp hq hq' hA ha hb
    rcases lt_or_gt_of_ne (hne hq hq' hA) with hlo|hhi
    · obtain ⟨u,rfl,_⟩ := high_lower_exists hp hc hlo
      have hB := u.b_pos hg
      let v := u.params hB
      let e := u.change hB
      have hneg : e.scale < 0 := by
        rw [u.change_scale hB]
        exact inv_lt_zero.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos u.hB) (u.small_pos hB))
      have h₀ := (u.mark_location hB hm hy).1
      obtain ⟨hL,hU,hV,_⟩ := u.residues hB
      have hqv : 1 < v.q := by rw [u.q_eq hB];linarith [u.a_gt]
      have hj : 2*(v.q-2)/5 ≤ DoubleParams.Node.j v := by
        rw [u.q_eq hB,u.j_eq hB];exact (u.b_large hg hq).le
      have hv := u.regular hB
      obtain ⟨g,hg',hex⟩ := reversed_graph e hv (u.change_trace hB) hneg
        hP hn hΓ.2.2 hm.1.1 (zero_lt_one.trans h₀)
      apply hex.not_gt
      apply g.exponent_neg hv.1
      · intro c hc
        exact DoubleParams.Node.low_attracts v hv hqv hU hV (u.delta_pos hB).le hj hg' h₀ hc
      · intro c hc
        exact DoubleParams.Node.high_attracts v hv hqv hL hU hV hc
    obtain ⟨u,rfl,_,hw⟩ := high_upper_exists hp hc hhi
    have hbig : u.P/5 < u.b := by
      have h₀ : 1/5 ≤ u.p.t*u.p.q := by
        linarith only [mul_le_mul_of_nonneg_left hq u.t_pos.le,u.p.t_mul u.q_den.ne']
      have hi := u.b_gt hw (u.y_lt hg)
      unfold Upper.b₀ at hi
      linarith only [hi,mul_le_mul_of_nonneg_right h₀ u.P_pos.le]
    have hB := (div_pos u.P_pos (show (0:ℝ)<5 by norm_num)).trans hbig
    let v := u.params hB
    let e := u.change hB
    have hneg : e.scale < 0 := by
      have hnc : c u.p u.r < 0 := neg_of_mul_neg_right (by rw [u.w_c];norm_num) hw.le
      have hσ : σ u.p u.r = -1 := ite_eq_left hnc
      rw [u.change_scale hB,u.mixed_eq,hσ,neg_neg,one_mul]
      exact inv_lt_zero.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos u.B_pos) (u.small_pos hB))
    have hm₀ : 0 < (e.map m).2 := by
      rw [u.change_ordinate hB]
      exact div_pos (ordinate_mark_pos _ _ u.hr u.hc hm.1 hy) (u.small_pos hB)
    have hqv : v.q < 0 := by rw [u.q_eq hB];linarith [u.a_gt]
    have ha' := u.residues hB (ε := 1) (by simpa)
    simp only [one_mul] at ha'
    obtain ⟨g,hg',hex⟩ := reversed_graph e (u.regular hB) (u.change_trace hB) hneg
      hP hn hΓ.2.2 hm.1.1 hm₀
    have hh := hg'.1 hqv
    change -(u.params hB).q*g.h < (1-(u.params hB).q)*(u.params hB).K at hh
    rw [u.q_eq hB,neg_neg,sub_neg_eq_add] at hh
    obtain ⟨x,_,_⟩ := g.contact_of_nonneg (u.regular hB) (hqv.trans zero_lt_one)
      ha'.1 ha'.2.1 ha'.2.2.1 hex (by
        intro y hy'
        have hyy := zero_lt_one.trans ((u.regular hB).1.trans hy'.1)
        have hcap := (mul_lt_mul_of_pos_left hy'.2 (zero_lt_one.trans u.a_gt)).trans hh
        exact (u.exterior_slope hB hw hyy (.inr hy'.1) hcap).trans (v.gamma_lt (u.regular hB)))
    obtain ⟨t,_,_,he',hd⟩ := UpperMean.contact_pair v (u.regular hB) u.a_gt
      (u.q_eq hB) hB (u.K_eq hB) x
    simp only [one_mul] at he' hd
    exact hbig.le.not_gt (t.at_gap u.a_gt ha'.2.1 ha'.2.2.1 he' hd).1
  have ha' : p.admissible := ⟨hp.1,⟨hp.2.2.1,hl,hp.2.1.ne',H.θ⟩,H.strict hs hl⟩
  exact ⟨ha',beta_of_gap ha' hg⟩

end ChamberInputs
end
