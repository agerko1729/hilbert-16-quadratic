/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendFlightRadius261
import FourCycles.RegularLimit
import FourCycles.Flow

/-! Compactness of noncollapsing quadratic periodic orbits.
The bounds are on the actual geometric diameter and physical period.
Complete laps are rescaled to period one. -/
open Set Filter FourCycles FourCycles.Saddle FourCycles.Confinement
open ChamberFlightRadius (euclid diameterPair)
open scoped Topology
noncomputable section
namespace ChamberPeriodicLimit

def speed (w : (Flow.Coeff × ℝ) × Plane) := w.1.2 • (Flow.field w.1.1).eval w.2
def trace (w : (Flow.Coeff × ℝ) × Plane) := w.1.2 * (Flow.field w.1.1).trace w.2

private theorem continuous_speed : Continuous speed := by
  unfold speed
  simp only [Flow.field,Field.eval,Poly.eval]
  fun_prop

private theorem continuous_trace : Continuous trace := by
  unfold trace
  simp only [Flow.field,Field.trace,Poly.dx,Poly.dy]
  fun_prop

variable {F : Field} {G : ℕ → Field} {K : Set Plane} {d T : ℝ}

/-- A Euclidean diameter witness passes to the limit. -/
theorem diameter_limit {f : ℕ → ℝ → Plane} {z : ℝ → Plane}
    (hp : ∀ n, Function.Periodic (f n) 1) (hz : Continuous z)
    (ht : TendstoUniformly f z atTop) (hd : ∀ n, diameterPair (range (f n)) d) :
    diameterPair (range z) d := by
  have h (n : ℕ) : ∃ u ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, d ≤ euclid (f n u.1-f n u.2) := by
    have hd' := hd n
    unfold diameterPair at hd'
    rw [← (hp n).image_Icc zero_lt_one 0,zero_add] at hd'
    obtain ⟨_,⟨s,hs,rfl⟩,_,⟨t,ht,rfl⟩,hh⟩ := hd'
    exact ⟨(s,t),⟨hs,ht⟩,hh⟩
  choose u hu hdiam using h
  obtain ⟨v,_,φ,hφ,hconv⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hu
  have hf : TendstoUniformly (f ∘ φ) z atTop := fun s hs => hφ.tendsto_atTop.eventually (ht s hs)
  have hs := hf.tendsto_comp hz.continuousAt hconv.fst_nhds
  have hu := hf.tendsto_comp hz.continuousAt hconv.snd_nhds
  have hc : Continuous euclid := by unfold euclid; fun_prop
  have hv := ge_of_tendsto ((hc.tendsto _).comp (hs.sub hu)) (Eventually.of_forall fun n => hdiam (φ n))
  exact ⟨_,mem_range_self v.1,_,mem_range_self v.2,hv⟩

private theorem undo {z : ℝ → Plane} (hT : 0 ≤ T) (hper : Function.Periodic z 1)
    (hz : ∀ t, HasDerivAt z (T • F.eval (z t)) t) (hd : 0 < d) (hdiam : diameterPair (range z) d) :
    ∃ U : Loop F, U.T = T ∧ lap U = z := by
  obtain ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,hh⟩ := hdiam
  have hdiff : z s ≠ z t := by
    intro eq
    rw [eq,sub_self] at hh
    simp only [euclid,Prod.fst_zero,Prod.snd_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),
      add_zero,Real.sqrt_zero] at hh
    exact hd.not_ge hh
  have hpos : 0 < T := by
    refine hT.lt_of_ne ?_
    intro he
    subst T
    have heq : ∀ x, deriv z x = 0 := by intro x; rw [(hz x).deriv,zero_smul]
    exact hdiff (is_const_of_deriv_eq_zero (fun x => (hz x).differentiableAt) heq s t)
  let y t := z (t/T)
  have he (u : ℝ) : y (T*u) = z u := by unfold y; rw [mul_div_cancel_left₀ _ hpos.ne']
  have hy : F.Solution y := by
    intro u
    have h := (hz (u/T)).scomp (h := fun t => t/T) u ((hasDerivAt_id' u).div_const T)
    simpa only [Function.comp_def,smul_smul,div_mul_cancel₀ _ hpos.ne',one_smul] using h
  have hm : ∃ a b, y a ≠ y b := ⟨T*s,T*t,by rw [he,he]; exact hdiff⟩
  have hp : Function.Periodic y T := by
    intro u
    unfold y
    rw [add_div,div_self hpos.ne',hper]
  exact ⟨⟨y,hy,hm,T,hpos,hp⟩,rfl,funext he⟩

def converges (G : ℕ → Field) (F : Field) :=
  Tendsto (fun n => Flow.coefficients (G n)) atTop (𝓝 (Flow.coefficients F))

variable (L : (n : ℕ) → Loop (G n))

structure Limit (U : Loop F) (φ : ℕ → ℕ) : Prop where
  mono : StrictMono φ
  period : Tendsto (fun n => (L (φ n)).T) atTop (𝓝 U.T)
  uniform : TendstoUniformly (fun n => lap (L (φ n))) (lap U) atTop
  derivative : TendstoUniformly (fun n => deriv (lap (L (φ n)))) (deriv (lap U)) atTop
  integral : Tendsto (fun n => divergenceIntegral (L (φ n))) atTop (𝓝 (divergenceIntegral U))

/-- Uniform convergence of complete laps and velocities on the real line,
with convergence of the physical periods and the divergence integrals. -/
theorem compact (hF : converges G F) (hK : IsCompact K) (hsub : ∀ n, range (L n).z ⊆ K)
    (hT : ∀ n, (L n).T ≤ T) (hd : 0 < d) (hdiam : ∀ n, diameterPair (range (L n).z) d) :
    ∃ U : Loop F, ∃ φ, Limit L U φ ∧ U.T ≤ T ∧ range U.z ⊆ K ∧ diameterPair (range U.z) d := by
  obtain ⟨t,ht,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ n, (L n).T∈Icc (0:ℝ) T from fun n => ⟨(L n).pos.le,hT n⟩)
  have htv := (hF.comp hψ.tendsto_atTop).prodMk_nhds hlim
  have hk' (n : ℕ) (s : ℝ) : lap (L n) s ∈ K := hsub n (mem_range_self _)
  obtain ⟨z,φ,hφ,hz,hp,hder⟩ := compact_ode hK (fun n s => hk' (ψ n) s)
    (fun n => lap_per (L (ψ n))) htv continuous_speed (fun n s => lap_deriv (L (ψ n)) s)
  let k := ψ ∘ φ
  change TendstoUniformly (fun n => lap (L (k n))) z atTop at hz
  have hc : Continuous z := continuous_iff_continuousAt.mpr (fun t => (hder t).continuousAt)
  have hdi := diameter_limit (fun n => lap_per (L (k n))) hc hz (d := d)
    (fun n => by rw [lap_range]; exact hdiam (k n))
  obtain ⟨U,heq,hl⟩ := undo (F := F) ht.1 hp hder hd hdi
  have htr := compose_limit hK (fun n s => hk' (k n) s) hz (htv.comp hφ.tendsto_atTop) continuous_trace
  have hu : TendstoUniformly (fun n s => (L (k n)).T * (G (k n)).trace (lap (L (k n)) s))
      (fun s => U.T * F.trace (lap U s)) atTop := by rw [heq,hl]; exact htr
  have H (n : ℕ) : Continuous (fun s => (L n).T * (G n).trace (lap (L n) s)) := by
    have hw : Continuous (lap (L n)) := (L n).continuous.comp (continuous_const.mul continuous_id)
    exact continuous_trace.comp
      ((show Continuous (fun _ : ℝ => (Flow.coefficients (G n), (L n).T)) from continuous_const).prodMk hw)
  have hh := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (Eventually.of_forall (fun n => (H (k n)).continuousOn)) hu.tendstoUniformlyOn
  have hv := compose_limit hK (fun n s => hk' (k n) s) hz (htv.comp hφ.tendsto_atTop) continuous_speed
  have lapD {F : Field} (u : Loop F) : deriv (lap u) = fun t => u.T • F.eval (lap u t) :=
    funext (fun t => (lap_deriv u t).deriv)
  refine ⟨U,k,⟨hψ.comp hφ,heq.symm ▸ hlim.comp hφ.tendsto_atTop,hl.symm ▸ hz,?_,?_⟩,
    heq.trans_le ht.2,?_,?_⟩
  · simp_rw [lapD]
    rw [heq,hl]
    exact hv
  · simpa only [lap_integral,divergenceIntegral] using hh
  · rw [←lap_range,hl]
    rintro _ ⟨s,rfl⟩
    exact hK.isClosed.mem_of_tendsto (hz.tendsto_at s) (Eventually.of_forall fun n => hk' (k n) s)
  rwa [←lap_range,hl]

def first {F : Field} (U : Loop F) : Prop := ∀ s∈Ioo 0 U.T, U.z s ≠ U.z 0

private theorem no_repeat {U : Loop F} (h : first U) {s t : ℝ} (hst : s<t) (hu : t<s+1) :
    lap U s ≠ lap U t := by
  intro he
  have hp := U.period_of_hit he.symm 0
  rw [zero_add] at hp
  exact h _ ⟨by linarith only [mul_lt_mul_of_pos_left hst U.pos],
      by linarith only [mul_lt_mul_of_pos_left hu U.pos]⟩ hp

private theorem unit_frame (F : Field) : ∃ B : Frame, ‖B.v‖=1 ∧ F.T B.v=0 := by
  obtain ⟨B,hB⟩ := radial_frame F
  let v := ‖B.v‖⁻¹ • B.v
  have h₀ : 0 < ‖B.v‖ := norm_pos_iff.mpr B.nonzero
  have hunit : ‖v‖=1 := by
    unfold v; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h₀),inv_mul_cancel₀ h₀.ne']
  have he : F.T v = 0 := by
    have hd (s : ℝ) (w : Plane) : F.T (s • w) = s^3 * F.T w := by
      dsimp [Field.T,Field.quad,Poly.quad,Poly.eval]; ring
    rw [show v = ‖B.v‖⁻¹ • B.v from rfl,hd,hB,mul_zero]
  obtain ⟨A,hA⟩ := Frame.exists_frame v (norm_pos_iff.mp (hunit.symm ▸ zero_lt_one))
  exact ⟨A,hA.symm ▸ hunit,hA.symm ▸ he⟩

private theorem three_level (U : Loop F) (B : Frame) (hB : F.T B.v = 0)
    {s t u : ℝ} (h₁ : B.y (lap U s)=B.y (lap U t)) (h₂ : B.y (lap U t)=B.y (lap U u)) :
    lap U s = lap U t ∨ lap U s = lap U u ∨ lap U t = lap U u := by
  obtain ⟨S⟩ := B.nonempty_span U hB
  have rep (z : ℝ) : ∃ v, U.z v = lap U z ∧ (v ∈ Icc S.a S.b ∨ v ∈ Icc S.b S.c) := by
    obtain ⟨v,hv,he⟩ := S.represent (U.T*z)
    exact ⟨v,he,(le_total v S.b).imp (fun h => ⟨hv.1.le,h⟩) (fun h => ⟨h,hv.2⟩)⟩
  obtain ⟨i,hi,hi'⟩ := rep s
  obtain ⟨j,hj,hj'⟩ := rep t
  obtain ⟨k,hk,hk'⟩ := rep u
  rw [←hi,←hj] at h₁
  rw [←hj,←hk] at h₂
  rw [←hi,←hj,←hk]
  have h₃ := h₁.trans h₂
  rcases hi' with h|h <;> rcases hj' with g|g <;> rcases hk' with e|e
  all_goals first
    | exact Or.inl (congrArg U.z (S.mono.injOn h g h₁))
    | exact Or.inl (congrArg U.z (S.anti.injOn h g h₁))
    | exact Or.inr (Or.inl (congrArg U.z (S.mono.injOn h e h₃)))
    | exact Or.inr (Or.inl (congrArg U.z (S.anti.injOn h e h₃)))
    | exact Or.inr (Or.inr (congrArg U.z (S.mono.injOn g e h₂)))
    | exact Or.inr (Or.inr (congrArg U.z (S.anti.injOn g e h₂)))

/-- Four alternating levels within a single traversal are impossible in
a projection whose normal velocity is affine on each level line. -/
private theorem no_four (U : Loop F) (hU : first U) (B : Frame) (hB : F.T B.v = 0)
    {a b c e h : ℝ} (hab : a<b) (hbc : b<c) (hce : c<e) (he : e≤a+1)
    (h₁ : B.y (lap U a)<h) (h₂ : h<B.y (lap U b))
    (h₃ : B.y (lap U c)<h) (h₄ : h<B.y (lap U e)) : False := by
  have hc : Continuous (fun t => B.y (lap U t)) :=
    B.y_cont.comp (U.continuous.comp (continuous_const.mul continuous_id))
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Ioo hab.le hc.continuousOn ⟨h₁,h₂⟩
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo' hbc.le hc.continuousOn ⟨h₃,h₂⟩
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo hce.le hc.continuousOn ⟨h₃,h₄⟩
  have hst : s < t := hs.2.trans ht.1
  have htu : t < u := ht.2.trans hu.1
  have hx : u < s+1 := by linarith only [he,hu.2,hs.1]
  rcases three_level U B hB (hs'.trans ht'.symm) (ht'.trans hu'.symm) with hh|hh|hh
  · exact no_repeat hU hst (htu.trans hx) hh
  · exact no_repeat hU (hst.trans htu) hx hh
  exact no_repeat hU htu (by linarith only [hx,hst]) hh

private theorem four (U : Loop F) (B : Frame) (hu : ¬first U) :
    ∃ a b c e h, a<b ∧ b<c ∧ c<e ∧ e≤a+1 ∧ B.y (lap U a)<h ∧ h<B.y (lap U b) ∧
      B.y (lap U c)<h ∧ h<B.y (lap U e) := by
  unfold first at hu
  push Not at hu
  obtain ⟨u,hu,he⟩ := hu
  let f t := B.y (lap U t)
  obtain ⟨i,j,hij⟩ : ∃ i j, f i < f j := by
    by_contra! h
    apply B.nonconstant U (f 0)
    intro s
    have ht := le_antisymm (h 0 (s/U.T)) (h (s/U.T) 0)
    simpa only [f,lap,mul_div_cancel₀ _ U.pos.ne'] using ht
  obtain ⟨h,hh,hh'⟩ := exists_between hij
  let q := u/U.T
  have hq : 0 < q := div_pos hu.1 U.pos
  have hq' : q < 1 := (div_lt_one U.pos).mpr hu.2
  have hp : Function.Periodic f q := by
    intro s
    have hh := U.period_of_hit he (U.T*s)
    rw [sub_zero] at hh
    unfold f lap q
    rw [mul_add,mul_div_cancel₀ _ U.pos.ne',hh]
  have hp' : Function.Periodic f (1-q) := by
    intro s
    have h := hp (s+(1-q))
    rw [show s+(1-q)+q=s+1 by ring] at h
    exact h.symm.trans (congrArg B.y (lap_per U s))
  have high (a t : ℝ) (ht : 0<t) (hper : Function.Periodic f t) (hl : f a < h) :
      ∃ b∈Ioo a (a+t), h<f b := by
    obtain ⟨b,hb,hv⟩ := hper.exists_mem_Ioc ht j a
    have hb' := hh'.trans_eq hv
    exact ⟨b,⟨hb.1,hb.2.lt_of_ne (fun eq => by rw [eq,hper] at hb'; exact hl.not_gt hb')⟩,hb'⟩
  obtain ⟨b,hb,hb'⟩ := high i q hq hp hh
  have hl : f (i+q)<h := (hp i).trans_lt hh
  obtain ⟨e,he,he'⟩ := high (i+q) (1-q) (sub_pos.mpr hq') hp' hl
  exact ⟨i,b,i+q,e,h,hb.1,hb.2,he.1,by linarith only [he.2],hh,hb',hl,he'⟩

/-- Even when the angular cubic changes root pattern, a subsequence of
unit radial directions converges. The corresponding level functions
cannot develop four strictly alternating values inside one lap. -/
theorem preserves_first (U : Loop F) (h : ∀ n, first (L n))
    (hc : ∀ t, Tendsto (fun n => lap (L n) t) atTop (𝓝 (lap U t))) : first U := by
  by_contra! bad
  choose B hB hrad using (fun n => unit_frame (G n))
  obtain ⟨v,hv,ψ,hψ,hlim⟩ := (isCompact_sphere (0 : Plane) 1).tendsto_subseq
    (show ∀ n, (B n).v ∈ Metric.sphere 0 1 by simpa only [Metric.mem_sphere,dist_zero_right] using hB)
  have hne : v ≠ 0 := by intro he; rw [he,Metric.mem_sphere,dist_self] at hv; exact zero_ne_one hv
  obtain ⟨V,he⟩ := Frame.exists_frame v hne
  have ht (t : ℝ) : Tendsto (fun n => (B (ψ n)).y (lap (L (ψ n)) t)) atTop (𝓝 (V.y (lap U t))) := by
    have hw : Continuous (fun z : Plane×Plane => wedge z.1 z.2) := by unfold wedge; fun_prop
    unfold Frame.y
    rw [he]
    exact (hw.tendsto _).comp (hlim.prodMk_nhds ((hc t).comp hψ.tendsto_atTop))
  obtain ⟨a,b,c,e,H,hab,hbc,hce,ha,h₁,h₂,h₃,h₄⟩ := four U V bad
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (((ht a).eventually_lt_const h₁).and
    (((ht b).eventually_const_lt h₂).and (((ht c).eventually_lt_const h₃).and
      ((ht e).eventually_const_lt h₄)))).exists
  exact no_four _ (h _) _ (hrad _) hab hbc hce ha h₁ h₂ h₃ h₄

theorem Limit.first {U : Loop F} {φ : ℕ → ℕ} {L : (n : ℕ) → Loop (G n)}
    (h : Limit L U φ) (hfirst : ∀ n, ChamberPeriodicLimit.first (L n)) :
    ChamberPeriodicLimit.first U :=
  preserves_first (fun n => L (φ n)) U (fun n => hfirst (φ n)) (fun t => h.uniform.tendsto_at t)

/-- Bounded first periods and noncollapse imply a regular simple limit
with one traversal, for unrestricted quadratic coefficients. -/
theorem compact_first (hF : converges G F) (hK : IsCompact K) (hsub : ∀ n, range (L n).z ⊆ K)
    (hfirst : ∀ n, first (L n)) (hT : ∀ n, (L n).T ≤ T)
    (hd : 0 < d) (hdiam : ∀ n, diameterPair (range (L n).z) d) :
    ∃ U : Loop F, ∃ φ, Limit L U φ ∧ first U ∧ U.T ≤ T ∧
      range U.z ⊆ K ∧ diameterPair (range U.z) d := by
  obtain ⟨U,φ,hlim,ht,hk,hh⟩ := compact L hF hK hsub hT hd hdiam
  exact ⟨U,φ,hlim,hlim.first hfirst,ht,hk,hh⟩

theorem params_converge {p : Params} {q : ℕ → Params}
    (hq : Tendsto (fun n => (q n).q) atTop (𝓝 p.q)) (hC : Tendsto (fun n => (q n).C) atTop (𝓝 p.C))
    (hA : Tendsto (fun n => (q n).A) atTop (𝓝 p.A)) (he : Tendsto (fun n => (q n).e) atTop (𝓝 p.e))
    (hj : Tendsto (fun n => (q n).j) atTop (𝓝 p.j)) (hnum : 1+2*p.q ≠ 0) :
    converges (fun n => (q n).field) p.field := by
  have hs : Tendsto (fun n => (q n).A / (1+2*(q n).q)) atTop (𝓝 (p.A/(1+2*p.q))) :=
    hA.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hq)) hnum
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact hq.prodMk_nhds tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact hC.prodMk_nhds tendsto_const_nhds
  · exact (tendsto_const_nhds.sub hA).prodMk_nhds tendsto_const_nhds
  · exact he.prodMk_nhds tendsto_const_nhds
  · exact hj.prodMk_nhds hs

/-- Keep the solution and its initial point, replacing the given period
by the traversal measured by the two arcs. -/
def traversal {p : Params} {U : Loop p.field} (a : TwoArcs p U) : Loop p.field :=
  ⟨U.z,U.ode,U.moves,a.c-a.a,sub_pos.mpr (a.ab.trans a.bc),a.periodic⟩

theorem traversal_first {p : Params} {U : Loop p.field} (a : TwoArcs p U) : first (traversal a) := by
  intro t ht he
  change t∈Ioo 0 (a.c-a.a) at ht
  have hp := U.period_of_hit (show U.z t=U.z 0 from he) a.a
  rw [sub_zero] at hp
  have h : a.y (a.a+t)=a.y a.a := congrArg Prod.snd hp
  have hu : a.a+t∈Ioo a.a a.c := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  rcases le_total (a.a+t) a.b with h₁|h₁
  · exact (a.rising_mono ⟨le_rfl,a.ab.le⟩ ⟨hu.1.le,h₁⟩ hu.1).ne h.symm
  exact (a.falling_anti ⟨h₁,hu.2.le⟩ ⟨a.bc.le,le_rfl⟩ hu.2).ne (a.cy.trans h.symm)

theorem paired {p : Params} {q : ℕ → Params} {U : (n : ℕ) → Loop (q n).field}
    (a : (n : ℕ) → TwoArcs (q n) (U n)) (hF : converges (fun n => (q n).field) p.field)
    (hK : IsCompact K) (hsub : ∀ n, range (U n).z ⊆ K) (hT : ∀ n, (a n).c-(a n).a ≤ T)
    (hd : 0 < d) (hdiam : ∀ n, diameterPair (range (U n).z) d) :
    ∃ u : Loop p.field, ∃ φ, Limit (fun n => traversal (a n)) u φ ∧ first u ∧ u.T≤T ∧
      range u.z ⊆ K ∧ diameterPair (range u.z) d :=
  compact_first (fun n => traversal (a n)) hF hK hsub (fun n => traversal_first (a n)) hT hd hdiam

/-- The bounds and first-period assumption need hold only on a tail. -/
theorem compact_eventually (hF : converges G F) (hK : IsCompact K) (hd : 0 < d)
    (h : ∀ᶠ n in atTop, first (L n) ∧ (L n).T ≤ T ∧
      range (L n).z ⊆ K ∧ diameterPair (range (L n).z) d) :
    ∃ U : Loop F, ∃ φ, Limit L U φ ∧ first U ∧ U.T ≤ T ∧
      range U.z ⊆ K ∧ diameterPair (range U.z) d := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let k (n : ℕ) := n+N
  have hk : StrictMono k := fun i j hij => Nat.add_lt_add_right hij N
  have H (n : ℕ) := hN (k n) (Nat.le_add_left _ _)
  obtain ⟨U,φ,hc,hu⟩ := compact_first (fun n => L (k n)) (hF.comp hk.tendsto_atTop)
    hK (fun n => (H n).2.2.1) (fun n => (H n).1) (fun n => (H n).2.1) hd (fun n => (H n).2.2.2)
  exact ⟨U,k ∘ φ,⟨hk.comp hc.mono,hc.period,hc.uniform,hc.derivative,hc.integral⟩,hu⟩

theorem paired_eventually {p : Params} {q : ℕ → Params} {U : (n : ℕ) → Loop (q n).field}
    (a : (n : ℕ) → TwoArcs (q n) (U n)) (hF : converges (fun n => (q n).field) p.field)
    (hK : IsCompact K) (hd : 0 < d)
    (h : ∀ᶠ n in atTop, (a n).c-(a n).a ≤ T ∧ range (U n).z ⊆ K ∧ diameterPair (range (U n).z) d) :
    ∃ u : Loop p.field, ∃ φ, Limit (fun n => traversal (a n)) u φ ∧ first u ∧ u.T≤T ∧
      range u.z ⊆ K ∧ diameterPair (range u.z) d :=
  compact_eventually (fun n => traversal (a n)) hF hK hd (h.mono fun n hn => ⟨traversal_first (a n),hn⟩)

namespace Limit

variable {L : (n : ℕ) → Loop (G n)} {U : Loop F} {φ : ℕ → ℕ} (h : Limit L U φ)
include h

/-- Hausdorff convergence of whole orbits, in the ambient plane metric. -/
theorem hausdorff :
    Tendsto (fun n => Metric.hausdorffDist (range (L (φ n)).z) (range U.z)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [Metric.tendstoUniformly_iff.mp h.uniform (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg Metric.hausdorffDist_nonneg,
    ←lap_range (L (φ n)),←lap_range U]
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · rintro _ ⟨t,rfl⟩
    exact ⟨lap U t,mem_range_self t,by rw [dist_comm]; exact (hn t).le⟩
  rintro _ ⟨t,rfl⟩
  exact ⟨lap (L (φ n)) t,mem_range_self t,(hn t).le⟩

theorem eventually_subset {V : Set Plane} (ho : IsOpen V) (hv : range U.z ⊆ V) :
    ∀ᶠ n in atTop, range (L (φ n)).z ⊆ V := by
  obtain ⟨δ,hδ,hV⟩ := U.compact.exists_thickening_subset_open ho hv
  filter_upwards [Metric.tendstoUniformly_iff.mp h.uniform δ hδ] with n hn
  rw [←lap_range]
  rintro _ ⟨t,rfl⟩
  apply hV
  have hs : lap U t ∈ range U.z := mem_range_self _
  have ht : dist (lap (L (φ n)) t) (lap U t) < δ := by rw [dist_comm];exact hn t
  exact Metric.mem_thickening_iff.mpr ⟨lap U t,hs,ht⟩

/-- The enclosed equilibria converge along the very same subsequence,
without any separate convergence assumption on the equilibrium positions. -/
theorem marks (hF : converges G F) {m : ℕ → Plane}
    (he : ∀ n, (G n).eval (m n)=0) (hs : ∀ n, Surrounds (range (L n).z) (m n)) :
    ∃ w∈F.good, Surrounds (range U.z) w ∧ Tendsto (m ∘ φ) atTop (𝓝 w) := by
  have hp : F.PeriodicOrbit (range U.z) := ⟨U.z,U.ode,U.moves,⟨U.T,U.pos,U.per⟩,rfl⟩
  obtain ⟨w,hw,hws,_⟩ := periodic_orbit_mark hp
  refine ⟨w,hw,hws,tendsto_nhds.mpr ?_⟩
  intro W ho hW
  obtain ⟨V,hv,hsub,hnear⟩ := mark_persistence hp hws hw.1 ho hW
  filter_upwards [h.eventually_subset hv hsub, (hF.comp h.mono.tendsto_atTop).eventually hnear] with n h₁ h₂
  exact h₂ _ h₁ _ (hs _) (he _)

theorem encloses (hF : converges G F) {m : ℕ → Plane} {w : Plane}
    (ht : Tendsto m atTop (𝓝 w)) (he : ∀ n, (G n).eval (m n)=0)
    (hs : ∀ n, Surrounds (range (L n).z) (m n)) : w∈F.good ∧ Surrounds (range U.z) w := by
  obtain ⟨v,hv,hvs,hconv⟩ := h.marks hF he hs
  rw [tendsto_nhds_unique (ht.comp h.mono.tendsto_atTop) hconv]
  exact ⟨hv,hvs⟩

end Limit

end ChamberPeriodicLimit
