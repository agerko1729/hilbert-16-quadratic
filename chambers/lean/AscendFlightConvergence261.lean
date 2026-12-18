/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendFlightCompact261
import AscendPeriodicLimit261
import FourCycles.HyperbolicSection

/-! A subsequential regular limit, or collapse to the mark, for upper
periodic orbits in the open range of the two flight estimates.
All multipliers are derivatives of physical first returns. -/

open Set Filter FourCycles FourCycles.Confinement
open ChamberFlightCompact (Family rectangle)
open ChamberFlightGap (Clear lesser greater timeOrder)
open ChamberFlightRadius (euclid diameterPair)
open ChamberPeriodicLimit (first Limit traversal traversal_first)
open scoped Topology
noncomputable section
namespace ChamberFlightConvergence

/-- The least physical period and its divergence integral depend only
on the orbit, independently of where the traversal begins. -/
theorem traversal_eq {F : Field} {U V : Loop F} (hu : first U) (hv : first V)
    (he : range U.z = range V.z) :
    U.T = V.T ∧ divergenceIntegral U = divergenceIntegral V := by
  obtain ⟨s,hs⟩ : V.z 0 ∈ range U.z := he.symm ▸ mem_range_self 0
  have h := (U.ode.shift s).unique V.ode (a := 0) (by simpa using hs)
  have hz (t : ℝ) : U.z (t+s) = V.z t := congrFun h t
  have heq : U.T = V.T := by
    rcases lt_trichotomy U.T V.T with hh|hh|hh
    · exact (hv _ ⟨U.pos,hh⟩ (by rw [←hz,add_comm,U.per,hs])).elim
    · exact hh
    have hw := V.per (-s)
    rw [←hz,←hz,add_right_comm,neg_add_cancel,zero_add] at hw
    exact (hu _ ⟨V.pos,hh⟩ hw).elim
  refine ⟨heq,?_⟩
  unfold divergenceIntegral
  rw [←heq]
  have hper : Function.Periodic (fun t => F.trace (U.z t)) U.T :=
    fun t => congrArg F.trace (U.per t)
  have hh := hper.intervalIntegral_add_eq 0 s
  simp only [zero_add] at hh
  simp_rw [←hz]
  rw [intervalIntegral.integral_comp_add_right (fun t => F.trace (U.z t)),zero_add,add_comm U.T,hh]

theorem return_loop {F : Field} {Γ : Orbit} {P : ℝ → ℝ} {u : ℝ}
    (hP : ReturnAt F Γ P u) :
    ∃ L : Loop F, range L.z = Γ ∧ first L ∧ deriv P u = Real.exp (divergenceIntegral L) := by
  obtain ⟨T,hT,z,hz,hper,hΓ,hno,hd⟩ := hP.multiplier
  let L : Loop F := ⟨z,hz,⟨T/2,0,hno _ ⟨half_pos hT,half_lt_self hT⟩⟩,T,hT,hper⟩
  exact ⟨L,hΓ,hno,hd⟩

theorem multiplier {F : Field} {P : ℝ → ℝ} {u : ℝ}
    {U : Loop F} (hf : first U) (hP : ReturnAt F (range U.z) P u) :
    deriv P u = Real.exp (divergenceIntegral U) := by
  obtain ⟨V,he,hv,hd⟩ := return_loop hP
  rw [hd,(traversal_eq hv hf he).2]

private theorem order_limit {s : Bool} {f : ℕ → ℝ} {y : ℝ}
    (h : Tendsto f atTop (𝓝 y)) (ho : ∀ᶠ n in atTop, timeOrder s (f n)) : timeOrder s y := by
  cases s
  · exact le_of_tendsto h ho
  exact ge_of_tendsto h ho

/-- A regular limiting periodic orbit with its enclosed mark, a physical
first return and convergence of its multiplier. Isolation is not assumed. -/
structure Regular {G : ℕ → Field} {F : Field} (L : (n : ℕ) → Loop (G n))
    (U : Loop F) (φ : ℕ → ℕ) (m : Plane) (s : Bool) (μ : ℕ → ℝ) : Prop where
  limit : Limit L U φ
  once : first U
  upper : range U.z ⊆ upperHalfPlane
  mark : m ∈ F.good
  enclosed : Surrounds (range U.z) m
  returns : ∃ P u, ReturnAt F (range U.z) P u
  tends : Tendsto (μ ∘ φ) atTop (𝓝 (Real.exp (divergenceIntegral U)))
  order : timeOrder s (Real.exp (divergenceIntegral U))

theorem Regular.physical {G : ℕ → Field} {F : Field} {L : (n : ℕ) → Loop (G n)}
    {U : Loop F} {φ : ℕ → ℕ} {m : Plane} {s : Bool} {μ : ℕ → ℝ}
    (h : Regular L U φ m s μ) {P : ℝ → ℝ} {u : ℝ} (hP : ReturnAt F (range U.z) P u) :
    Tendsto (μ ∘ φ) atTop (𝓝 (deriv P u)) ∧ timeOrder s (deriv P u) := by
  rw [multiplier h.once hP]
  exact ⟨h.tends,h.order⟩

/-- The given sequence consists of upper physical first returns enclosing
marked equilibria. The inequality is needed only eventually. -/
structure Returns (p : ℕ → Params) (m : ℕ → Plane) (Γ : ℕ → Orbit)
    (s : Bool) (P : ℕ → ℝ → ℝ) (u : ℕ → ℝ) : Prop where
  mark : ∀ n, (p n).field.eval (m n) = 0
  enclosed : ∀ n, Surrounds (Γ n) (m n)
  upper : ∀ n, Γ n ⊆ upperHalfPlane
  ret : ∀ n, ReturnAt (p n).field (Γ n) (P n) (u n)
  order : ∀ᶠ n in atTop, timeOrder s (deriv (P n) (u n))

def RegularSubsequence (p : ℕ → Params) (q : Params) (Γ : ℕ → Orbit)
    (m : Plane) (s : Bool) (P : ℕ → ℝ → ℝ) (u : ℕ → ℝ) (D : ℝ) : Prop :=
  ∃ L : (n : ℕ) → Loop (p n).field, (∀ n, range (L n).z = Γ n ∧ first (L n)) ∧
    ∃ U : Loop q.field, ∃ φ, Regular L U φ m s (fun n => deriv (P n) (u n)) ∧
      diameterPair (range U.z) D

variable {X : Type*} [TopologicalSpace X] {p : X → Params} {m : X → Plane}
    {x : X} {i : ℕ → X} {s : Bool} {D : ℝ}
    {Γ : ℕ → Orbit} {P : ℕ → ℝ → ℝ} {u : ℕ → ℝ}

/-- Any choices of initial points for the physical traversals are allowed.
A diameter lower bound on an infinite subsequence suffices. -/
theorem bounded_laps (h : Family p m x) (hi : Tendsto i atTop (𝓝 x))
    (hs : lesser s (p x) < greater s (p x)) (hz : Clear s (p x) (m x))
    (hr : Returns (p ∘ i) (m ∘ i) Γ s P u)
    (L : (n : ℕ) → Loop (p (i n)).field) (hΓ : ∀ n, range (L n).z = Γ n)
    (hf : ∀ n, first (L n)) (hD : 0 < D) (hd : ∃ᶠ n in atTop, diameterPair (Γ n) D) :
    ∃ U : Loop (p x).field, ∃ φ, Regular L U φ (m x) s (fun n => deriv (P n) (u n)) ∧
      diameterPair (range U.z) D := by
  have hF : ChamberPeriodicLimit.converges (fun n => (p (i n)).field) (p x).field :=
    ChamberPeriodicLimit.params_converge (h.q.tendsto.comp hi) (h.C.tendsto.comp hi)
      (h.A.tendsto.comp hi) (h.e.tendsto.comp hi) (h.j.tendsto.comp hi) h.range.range.2.2.2
  obtain ⟨a,b,w,T,ha,hh⟩ := ChamberFlightCompact.uniform h hD hs hz
  have hb : ∀ᶠ n in atTop, diameterPair (Γ n) D →
      range (L n).z ⊆ rectangle a b w ∧ (L n).T ≤ T := by
    filter_upwards [hi.eventually hh,hr.order] with n hh' ho hw
    obtain ⟨hk,V,hV,t,ht⟩ := hh' (hr.mark n) (Γ n) (P n) (u n)
      (hr.upper n) (hr.ret n) ho (fun _ => hw)
    have he := traversal_eq (hf n) (traversal_first t)
      (show range (L n).z = range (traversal t).z from (hΓ n).trans hV.symm)
    exact ⟨(hΓ n).symm ▸ hk,he.1.le.trans ht⟩
  obtain ⟨ψ,hψ,hd'⟩ := extraction_of_frequently_atTop hd
  have ht : ∀ᶠ n in atTop, first (L (ψ n)) ∧ (L (ψ n)).T ≤ T ∧
      range (L (ψ n)).z ⊆ rectangle a b w ∧ diameterPair (range (L (ψ n)).z) D := by
    filter_upwards [hψ.tendsto_atTop.eventually hb] with n hn
    obtain ⟨hk,htt⟩ := hn (hd' n)
    exact ⟨hf _,htt,hk,(hΓ (ψ n)).symm ▸ hd' n⟩
  obtain ⟨U,φ,hc,hu,_,hk,hdiam⟩ := ChamberPeriodicLimit.compact_eventually
    (fun n => L (ψ n)) (hF.comp hψ.tendsto_atTop) (isCompact_Icc.prod isCompact_Icc) hD ht
  let k := ψ ∘ φ
  have hl : Limit L U k := ⟨hψ.comp hc.mono,hc.period,hc.uniform,hc.derivative,hc.integral⟩
  have hmark := hl.encloses hF (h.center.tendsto.comp hi) hr.mark
    (fun n => (hΓ n).symm ▸ hr.enclosed n)
  have hp : (p x).field.PeriodicOrbit (range U.z) := ⟨U.z,U.ode,U.moves,⟨U.T,U.pos,U.per⟩,rfl⟩
  obtain ⟨B⟩ := Retention.section_exists hp
  have hm (n : ℕ) : deriv (P n) (u n) = Real.exp (divergenceIntegral (L n)) :=
    multiplier (hf n) ((hΓ n).symm ▸ hr.ret n)
  have hm' : Tendsto (fun n => deriv (P (k n)) (u (k n))) atTop (𝓝 (Real.exp (divergenceIntegral U))) := by
    simp_rw [hm]
    exact (Real.continuous_exp.tendsto _).comp hl.integral
  refine ⟨U,k,⟨hl,hu,?_,hmark.1,hmark.2,⟨_,_,B.return_at hp⟩,hm',
    order_limit hm' (hl.mono.tendsto_atTop.eventually hr.order)⟩,hdiam⟩
  exact fun z hz' => ha.trans_le (hk hz').2.1

theorem bounded (h : Family p m x) (hi : Tendsto i atTop (𝓝 x))
    (hs : lesser s (p x) < greater s (p x)) (hz : Clear s (p x) (m x))
    (hr : Returns (p ∘ i) (m ∘ i) Γ s P u)
    (hD : 0 < D) (hd : ∃ᶠ n in atTop, diameterPair (Γ n) D) :
    RegularSubsequence (p ∘ i) (p x) Γ (m x) s P u D := by
  choose L hΓ hf _ using (fun n => return_loop (hr.ret n))
  exact ⟨L,fun n => ⟨hΓ n,hf n⟩,bounded_laps h hi hs hz hr L hΓ hf hD hd⟩

/-- From an enclosed mark, the ray opposite any orbit point meets the
orbit. Thus a lower bound on even one radius supplies a diameter bound. -/
theorem diameter_of_radius {Γ : Orbit} {m z : Plane} {d : ℝ} (hm : Surrounds Γ m)
    (hz : z ∈ Γ) (hd : d ≤ euclid (z-m)) : diameterPair Γ d := by
  have he : m ≠ z := by intro e; exact hm.1 (e ▸ hz)
  obtain ⟨B,hB⟩ := Frame.exists_frame (m-z) (sub_ne_zero.mpr he)
  obtain ⟨t,ht,hx⟩ := B.flip.surrounds_ray hm 1 (by norm_num)
  let x := B.flip.point (B.flip.x m) (B.flip.y m+1*t)
  have heq : x = m+t • (m-z) := by
    calc
      x = B.flip.point (B.flip.x m) (B.flip.y m) + t • B.v := by
        apply Prod.ext <;> dsimp [x,Frame.point,Frame.flip] <;> ring
      _ = m+t • (m-z) := by rw [Frame.point_xy,hB]
  refine ⟨z,hz,x,hx,hd.trans ?_⟩
  rw [heq]
  have hu : euclid (z-(m+t • (m-z)))^2 = (1+t)^2 * euclid (z-m)^2 := by
    rw [ChamberFlightRadius.euclid_sq,ChamberFlightRadius.euclid_sq]
    dsimp; ring
  apply (sq_le_sq₀ (ChamberFlightRadius.euclid_nonneg _) (ChamberFlightRadius.euclid_nonneg _)).mp
  rw [hu]
  apply le_mul_of_one_le_left (sq_nonneg _)
  nlinarith only [ht,sq_nonneg t]

/-- Uniform shrinking of whole orbits to a single limiting point. -/
def Shrinks (Γ : ℕ → Orbit) (m : Plane) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Γ n, euclid (z-m) < ε

theorem shrinks_of_small {m : ℕ → Plane} {w : Plane} (hc : Tendsto m atTop (𝓝 w))
    (he : ∀ n, Surrounds (Γ n) (m n)) (hd : ∀ d > 0, ∀ᶠ n in atTop, ¬diameterPair (Γ n) d) :
    Shrinks Γ w := by
  intro ε hε
  have h : Continuous (fun v => euclid (w-v)) := by unfold euclid; fun_prop
  have hi : euclid (w-w) < ε/2 := by simpa [euclid] using half_pos hε
  filter_upwards [((h.tendsto _).comp hc).eventually_lt_const hi,hd _ (half_pos hε)] with n hn hw z hz
  have hr : euclid (z-m n) < ε/2 :=
    lt_of_not_ge (fun h' => hw (diameter_of_radius (he n) hz h'))
  have hb := ChamberFlightRadius.euclid_sub (z-m n) (w-m n)
  rw [sub_sub_sub_cancel_right] at hb
  exact hb.trans_lt ((add_lt_add hr hn).trans_eq (add_halves ε))

/-- A limiting equilibrium of nonzero trace supplies a positive
diameter bound by the uniform exclusion estimate around the mark. -/
theorem diameter_of_trace (h : Family p m x) (hi : Tendsto i atTop (𝓝 x))
    (hr : Returns (p ∘ i) (m ∘ i) Γ s P u) (ht : (p x).field.trace (m x) ≠ 0) :
    ∃ D > 0, ∀ᶠ n in atTop, diameterPair (Γ n) D := by
  obtain ⟨r,hpos,hsep⟩ := ChamberFlightRadius.uniform p m x h.A h.q h.C h.e h.center h.mark h.det zero_lt_one
  refine ⟨r,hpos,?_⟩
  filter_upwards [hi.eventually hsep] with n hn
  obtain ⟨L,hL,_,_⟩ := return_loop (hr.ret n)
  have hz : L.z 0 ∈ Γ n := hL ▸ mem_range_self 0
  exact diameter_of_radius (hr.enclosed n) hz
    (hn (hr.mark n) _ (hr.ret n).periodic (fun he => (ht he).elim) _ hz)

/-- If the sequence has no subsequence with a regular limit, the entire
sequence shrinks to the mark and the limiting trace vanishes. -/
theorem dichotomy (h : Family p m x) (hi : Tendsto i atTop (𝓝 x))
    (hs : lesser s (p x) < greater s (p x)) (hz : Clear s (p x) (m x))
    (hr : Returns (p ∘ i) (m ∘ i) Γ s P u) :
    ((p x).field.trace (m x) = 0 ∧ Shrinks Γ (m x)) ∨
      ∃ D > 0, RegularSubsequence (p ∘ i) (p x) Γ (m x) s P u D := by
  by_cases hd : ∃ D > 0, ∃ᶠ n in atTop, diameterPair (Γ n) D
  · obtain ⟨D,hD,hw⟩ := hd
    exact .inr ⟨D,hD,bounded h hi hs hz hr hD hw⟩
  have ht : (p x).field.trace (m x) = 0 := by
    by_contra he
    obtain ⟨d,hd',hb⟩ := diameter_of_trace h hi hr he
    exact hd ⟨d,hd',hb.frequently⟩
  push Not at hd
  exact .inl ⟨ht,shrinks_of_small (h.center.tendsto.comp hi) hr.enclosed hd⟩

/-- The sequence formulation uses convergence of the actual quadratic
coefficients; the limiting equilibrium identity and positive half-plane
condition follow from the hypotheses on the enclosed marks. -/
private abbrev Data := ℝ × ℝ × ℝ × ℝ × ℝ × Plane
private def pack (p : Params) (m : Plane) : Data := (p.q,p.C,p.A,p.e,p.j,m)
private def param (x : Data) : Params := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1⟩
private def mark (x : Data) : Plane := x.2.2.2.2.2

section Sequence

variable {q : ℕ → Params} {b : ℕ → Plane} {p₀ : Params} {m₀ : Plane}

private theorem pack_converges (hF : ChamberPeriodicLimit.converges (fun n => (q n).field) p₀.field)
    (hm : Tendsto b atTop (𝓝 m₀)) :
    Tendsto (fun n => pack (q n) (b n)) atTop (𝓝 (pack p₀ m₀)) := by
  have hcomp (j : Fin 6) := (tendsto_pi_nhds.mp hF j).fst_nhds
  have hq : Tendsto (fun n => (q n).q) atTop (𝓝 p₀.q) := hcomp 0
  have hC : Tendsto (fun n => (q n).C) atTop (𝓝 p₀.C) := hcomp 2
  have hA' : Tendsto (fun n => 1-(q n).A) atTop (𝓝 (1-p₀.A)) := hcomp 3
  have hA : Tendsto (fun n => (q n).A) atTop (𝓝 p₀.A) := by
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := (1:ℝ))).sub hA'
  have hE : Tendsto (fun n => (q n).e) atTop (𝓝 p₀.e) := hcomp 4
  have hJ : Tendsto (fun n => (q n).j) atTop (𝓝 p₀.j) := hcomp 5
  exact hq.prodMk_nhds (hC.prodMk_nhds (hA.prodMk_nhds (hE.prodMk_nhds (hJ.prodMk_nhds hm))))

private theorem mark_limit (hr : Returns q b Γ s P u)
    (hF : ChamberPeriodicLimit.converges (fun n => (q n).field) p₀.field)
    (hm : Tendsto b atTop (𝓝 m₀)) (hp : ChamberForceEnvelope.Sector p₀) :
    p₀.field.eval m₀=0 ∧ 0<m₀.2 := by
  have hc : Continuous (fun v : Flow.Coeff × Plane => (Flow.field v.1).eval v.2) := by
    unfold Flow.field Field.eval Poly.eval
    fun_prop
  have hv : Tendsto (fun n => (q n).field.eval (b n)) atTop (𝓝 (p₀.field.eval m₀)) :=
    by
      have hv := (hc.tendsto _).comp (hF.prodMk_nhds hm)
      simpa only [Function.comp_def,Flow.field_coefficients] using hv
  simp_rw [hr.mark] at hv
  have hmark : p₀.field.eval m₀=0 := tendsto_nhds_unique hv tendsto_const_nhds
  have hy (n : ℕ) : 0 < (b n).2 := by
    let B : Frame := ⟨(1,0),(0,1),by simp [wedge]⟩
    obtain ⟨t,ht,h₀⟩ := B.surrounds_ray (hr.enclosed n) (-1) (by norm_num)
    have he' := hr.upper n h₀
    change 0 < (B.point _ _).2 at he'
    dsimp [B,Frame.point,Frame.y,wedge] at he'
    linarith only [ht,he']
  have h₀ : 0 ≤ m₀.2 := ge_of_tendsto hm.snd_nhds (Eventually.of_forall fun n => (hy n).le)
  have hpos : 0 < m₀.2 := h₀.lt_of_ne (by
    intro e
    have hh := congrArg Prod.snd hmark
    simp only [Params.field,Field.eval,Poly.eval,←e,zero_mul,mul_zero,zero_add,add_zero,Prod.snd_zero] at hh
    have ha := hp.A
    have hq' := hp.q
    exact (show 0 < p₀.A/(1+2*p₀.q) by positivity).ne' hh)
  exact ⟨hmark,hpos⟩

private theorem packed (hr : Returns q b Γ s P u)
    (hF : ChamberPeriodicLimit.converges (fun n => (q n).field) p₀.field)
    (hm : Tendsto b atTop (𝓝 m₀)) (hp : ChamberForceEnvelope.Sector p₀) (he : 0<p₀.field.det m₀) :
    Family param mark (pack p₀ m₀) ∧ Tendsto (fun n => pack (q n) (b n)) atTop (𝓝 (pack p₀ m₀)) := by
  obtain ⟨hmark,hpos⟩ := mark_limit hr hF hm hp
  have h : ContinuousAt (id : Data → Data) (pack p₀ m₀) := continuousAt_id
  exact ⟨⟨h.snd.snd.fst,h.fst,h.snd.fst,h.snd.snd.snd.fst,h.snd.snd.snd.snd.fst,
    h.snd.snd.snd.snd.snd,hp,hmark,hpos,he⟩,pack_converges hF hm⟩

theorem sequence_bounded (hr : Returns q b Γ s P u)
    (hF : ChamberPeriodicLimit.converges (fun n => (q n).field) p₀.field)
    (hm : Tendsto b atTop (𝓝 m₀)) (hp : ChamberForceEnvelope.Sector p₀)
    (he : 0<p₀.field.det m₀) (hs : lesser s p₀ < greater s p₀) (hz : Clear s p₀ m₀)
    (hD : 0<D) (hd : ∃ᶠ n in atTop, diameterPair (Γ n) D) :
    RegularSubsequence q p₀ Γ m₀ s P u D := by
  obtain ⟨h,hi⟩ := packed hr hF hm hp he
  exact bounded h hi hs hz hr hD hd

theorem sequence (hr : Returns q b Γ s P u)
    (hF : ChamberPeriodicLimit.converges (fun n => (q n).field) p₀.field)
    (hm : Tendsto b atTop (𝓝 m₀)) (hp : ChamberForceEnvelope.Sector p₀)
    (he : 0<p₀.field.det m₀) (hs : lesser s p₀ < greater s p₀) (hz : Clear s p₀ m₀) :
    (p₀.field.trace m₀=0 ∧ Shrinks Γ m₀) ∨ ∃ D > 0, RegularSubsequence q p₀ Γ m₀ s P u D := by
  obtain ⟨h,hi⟩ := packed hr hF hm hp he
  exact dichotomy h hi hs hz hr

/-- On the actual two arcs, the outer duration minus the inner duration
equals the logarithm of the multiplier on any physical section. -/
theorem ordered_iff {p : Params} {L : Loop p.field} (a : Saddle.TwoArcs p L)
    (h : p.saddleRange) {P : ℝ → ℝ} {u : ℝ} (hP : ReturnAt p.field (range L.z) P u) :
    timeOrder s (deriv P u) ↔
      (if s then (a.paired h).i.duration ≤ (a.paired h).e.duration
            else (a.paired h).e.duration ≤ (a.paired h).i.duration) := by
  have he : divergenceIntegral (traversal a) = (a.paired h).e.duration - (a.paired h).i.duration := by
    rw [a.paired_duration]
    have hv : Function.Periodic (fun t => p.field.trace (L.z t)) (a.c-a.a) :=
      fun t => congrArg p.field.trace (a.periodic t)
    have hv' := hv.intervalIntegral_add_eq 0 a.a
    rw [zero_add,add_sub_cancel] at hv'
    exact hv'
  rw [multiplier (traversal_first a) hP,he]
  cases s
  · exact Real.exp_le_one_iff.trans sub_nonpos
  exact Real.one_le_exp_iff.trans sub_nonneg

/-- The duration version of the dichotomy constructs the return sections,
so these are not assumptions on the input orbits. -/
theorem flights {L : (n : ℕ) → Loop (q n).field} (a : (n : ℕ) → Saddle.TwoArcs (q n) (L n))
    (hr : ∀ n, (q n).saddleRange) (hm' : ∀ n, (q n).field.eval (b n) = 0)
    (hs' : ∀ n, Surrounds (range (L n).z) (b n))
    (ho : ∀ᶠ n in atTop, if s then ((a n).paired (hr n)).i.duration ≤ ((a n).paired (hr n)).e.duration
                             else ((a n).paired (hr n)).e.duration ≤ ((a n).paired (hr n)).i.duration)
    (hF : ChamberPeriodicLimit.converges (fun n => (q n).field) p₀.field)
    (hm : Tendsto b atTop (𝓝 m₀)) (hp : ChamberForceEnvelope.Sector p₀)
    (he : 0<p₀.field.det m₀) (hs : lesser s p₀ < greater s p₀) (hz : Clear s p₀ m₀) :
    (p₀.field.trace m₀=0 ∧ Shrinks (fun n => range (L n).z) m₀) ∨
      ∃ (P : ℕ → ℝ → ℝ) (u : ℕ → ℝ), Returns q b (fun n => range (L n).z) s P u ∧
        ∃ D > 0, RegularSubsequence q p₀ (fun n => range (L n).z) m₀ s P u D := by
  have hret (n : ℕ) : ∃ P u, ReturnAt (q n).field (range (L n).z) P u := by
    have hv : (q n).field.PeriodicOrbit (range (L n).z) :=
      ⟨(L n).z,(L n).ode,(L n).moves,⟨(L n).T,(L n).pos,(L n).per⟩,rfl⟩
    obtain ⟨B⟩ := Retention.section_exists hv
    exact ⟨_,_,B.return_at hv⟩
  choose P u hu using hret
  have hr' : Returns q b (fun n => range (L n).z) s P u := by
    refine ⟨hm',hs',?_,hu,ho.mono fun n hn => (ordered_iff (a n) (hr n) (hu n)).mpr hn⟩
    rintro n _ ⟨t,rfl⟩
    exact (a n).pos t
  rcases sequence hr' hF hm hp he hs hz with h|h
  · exact .inl h
  exact .inr ⟨P,u,hr',h⟩

end Sequence

end ChamberFlightConvergence
