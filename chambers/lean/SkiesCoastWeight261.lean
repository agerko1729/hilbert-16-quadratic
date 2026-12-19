import SkiesMiddleTerminal261
open Set Filter Function Relation
open scoped Topology
noncomputable section
namespace Chambers.Limit.SaddleProduct
open Chambers.Return
open SoleKnot (reaches stack)
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {z:ι→ℝ→Space} {x : ℝ → Space} {p q : Space}
def Common (f:Coeff):=∀M N:Network f,∃u∈M.knots,u∈N.knots
theorem path {V:Set Space} (h:TransGen (graphOn f V) p q):TransGen (edge f) p q:=by
  induction h with
  | single h=>exact .single h.2.2
  | tail h e ih=>exact ih.tail e.2.2
theorem terminal (hx : limitOrbit l F T x) (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f)
    (hh : Common f) (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hp : p∈fixed f) (he : Tendsto x atTop (𝓝 p)) : ∃N:Network f,p∈N.knots := by
  let S := {p∈fixed f|∃y,limitOrbit l F T y ∧ Tendsto y atTop (𝓝 p)}
  have hfin := simple_finite_fixed h₁ h₂
  have hS : S.Finite := hfin.subset fun _ h=>h.1
  have hs : p∈S := ⟨hp,x,hx,he⟩
  have hsucc : ∀a∈S,∃b∈S,edge f a b := by
    rintro a ⟨ha,z,hz,hza⟩
    obtain ⟨v,hv,hv',hv''⟩ := WithCut.follows h₁ h₂ hf ht hz ha hza
    obtain ⟨u,hu,hu',hu''⟩ := WithCut.precedes h₁ h₂ hf ht hv ha hv''
    obtain ⟨b,hb,hb'⟩ := (hv.ends hf ht hfin).2
    exact ⟨b,⟨hb,v,hv,hb'⟩,hu.simple_saddle h₁ h₂ hf ht hu'.solution ha hu'',
      hv.simple_saddle h₁ h₂ hf ht hv'.solution hb hb',v,hv',hv'',hb'⟩
  have hpred : ∀a∈S,∃b∈S,edge f b a := by
    rintro a ⟨ha,z,hz,hza⟩
    obtain ⟨v,hv,hv',hv''⟩ := WithCut.follows h₁ h₂ hf ht hz ha hza
    obtain ⟨u,hu,hu',hu''⟩ := WithCut.precedes h₁ h₂ hf ht hv ha hv''
    obtain ⟨b,hb,hb'⟩ := (hu.ends hf ht hfin).1
    obtain ⟨y,hy,hy',hy''⟩ := WithCut.precedes h₁ h₂ hf ht hu hb hb'
    exact ⟨b,⟨hb,y,hy,hy''⟩,hy.simple_saddle h₁ h₂ hf ht hy'.solution hb hy'',
      hu.simple_saddle h₁ h₂ hf ht hu'.solution ha hu'',u,hu',hb',hu''⟩
  obtain ⟨a,ha,ha'⟩ := reaches hS hs hsucc
  obtain ⟨b,hb,hb'⟩ := reaches (r:=fun a b=>edge f b a) hS hs hpred
  have reverse {a b : Space} (h : TransGen (fun a b=>edge f b a) a b) : TransGen (edge f) b a := by
    induction h with
    | single h=>exact .single h
    | tail h e ih=>exact (TransGen.single e).trans ih
  obtain ⟨M,hM⟩:=stack ha'
  obtain ⟨N,hN⟩:=stack (reverse hb')
  obtain ⟨u,hu,hv⟩:=hh M N
  exact stack (((ha.trans (path (M.go a hM u hu))).trans (path (N.go u hv b hN))).trans (reverse hb))

structure Weight where
  s:ℝ
  m:ℝ
namespace Weight
variable (w:Weight)
def rate (f:Coeff) (z:Space):=w.s*divS f z +w.m*radial f z
def Quiet (f:Coeff) (x:ℝ→Space) (u:ℝ):=w.s*duration (divS f ∘ x) u≤0
def Valid (f:Coeff):=Common f ∧ ∀N:Network f,∀u∈N.knots,0<w.rate f u
theorem joint:Continuous (fun u:Coeff×Space=>w.rate u.1 u.2):=by
  unfold rate divS Lyap.homD radial hom;fun_prop
theorem cont (f:Coeff):Continuous (w.rate f):=w.joint.comp (continuous_const.prodMk continuous_id)
theorem quiet {u:ℝ} (h:ClosedOrbit f x u) (he:w.Quiet f x u):
    ∃y,ClosedOrbit f y u ∧ ∀t∈Icc 0 u,duration (w.rate f ∘ y) t≤0:=by
  have hc:Continuous (radial f ∘ x):=(show Continuous (radial f) by unfold radial hom;fun_prop).comp h.toTrajectory.cont
  have hd:Continuous (divS f ∘ x):=(smooth_divS f).comp h.toTrajectory.cont
  have hg:=h.toTrajectory.height u 0
  rw [show x u=x 0 by simpa using h.periodic 0] at hg
  have hv:duration (radial f ∘ x) u=0:=by
    have hb:=Real.exp_injective (mul_left_cancel₀ (h.interior 0).ne' hg)
    simpa [duration] using hb
  have ht:duration (w.rate f ∘ x) u≤0:=by
    unfold duration
    change (∫t in (0:ℝ)..u, w.s*(divS f ∘ x) t+w.m*(radial f ∘ x) t)≤0
    rw [intervalIntegral.integral_add ((hd.const_mul _).intervalIntegrable _ _) ((hc.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    change w.s*duration _ u+w.m*duration (radial f ∘ x) u≤0
    rw [hv,mul_zero,add_zero];exact he
  obtain ⟨a,ha⟩:=prefix_start ((w.cont f).comp h.toTrajectory.cont)
    (fun t=>congrArg (w.rate f) (h.periodic t)) h.pos ht
  exact ⟨_,h.shift a,ha⟩
theorem compact_lower (hf : Tendsto F l (𝓝 f))
    (hz : ∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (z n) (T n))
    (hx : ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t)))
    {a b c : ℝ} (h : ∀ t∈Icc a b, c<w.rate f (x t)) :
    ∀ᶠ n in (l:Filter ι), ∀ t∈Icc a b, c≤w.rate (F n) (z n t) := by
  by_contra hn
  have hh := Ultrafilter.eventually_not.mpr hn
  push Not at hh
  obtain ⟨u,hu⟩ := hh.choice
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map u) (hu.mono fun _ h => h.1)
  have he := Solution.moving_time (hz.mono fun _ h => h.toTrajectory.solution) hf
    (show Tendsto u l (𝓝 t) from ht') (hx t)
  have hv := (w.joint.tendsto (f,x t)).comp (hf.prodMk_nhds he)
  exact (h t ht).not_ge (le_of_tendsto hv (hu.mono fun _ h => h.2.le))

theorem expanding_impossible (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : w.Valid f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hz : ∀ᶠ n in (l:Filter ι), ∃ z, ClosedOrbit (F n) z (T n) ∧ w.Quiet (F n) z (T n)) : False := by
  have hz' : ∀ᶠ n in (l:Filter ι), ∃ x, ClosedOrbit (F n) x (T n) ∧
      ∀ t∈Icc 0 (T n), duration (w.rate (F n) ∘ x) t≤0 := by
    filter_upwards [hz] with n h
    obtain ⟨z,hz,he⟩ := h
    exact w.quiet hz he
  obtain ⟨z,hz'⟩ := hz'.choice
  have hz := hz'.mono fun _ h => h.1
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have hh : limitOrbit l F T x := ⟨z,hz,hx'⟩
  obtain ⟨q,hq,he⟩ := (hh.ends hf ht (simple_finite_fixed h₁ h₂)).2
  obtain ⟨N,hN⟩:=terminal hh h₁ h₂ h₃.1 hf ht hq he
  have hp:=h₃.2 N q hN
  obtain ⟨c,hc,hc'⟩ := exists_between hp
  obtain ⟨a,ha⟩ := eventually_atTop.mp (he.eventually ((w.cont f).continuousAt.eventually_const_lt hc'))
  let r := max 0 a
  have hr : 0≤r := le_max_left ..
  obtain ⟨d,hw⟩ := (disk_compact.image (w.cont f)).bddBelow
  have hlow : ∀ t∈Icc 0 r, d-1<w.rate f (x t) :=
    fun t _ => (sub_lt_self d one_pos).trans_le (hw (mem_image_of_mem _ (hx.mem t)))
  let b := r+(|(d-1)*r|+1)/c
  have hb : r≤b := le_add_of_nonneg_right (by positivity)
  have hhigh : ∀ t∈Icc r b, c<w.rate f (x t) := fun t h => ha t ((le_max_right ..).trans h.1)
  obtain ⟨n,⟨hn,hprefix⟩,ht,hlo,hhi⟩ := (hz'.and ((ht.eventually (eventually_ge_atTop b)).and
    ((w.compact_lower hf hz hx' hlow).and (w.compact_lower hf hz hx' hhigh)))).exists
  have hd := (w.cont (F n)).comp hn.toTrajectory.cont
  have h₄ := duration_lower hd hr hlo
  have h₅ := duration_lower hd hb hhi
  have h₆ := hprefix b ⟨hr.trans hb,ht⟩
  have h₇ : c*(b-r)=|(d-1)*r|+1 := by unfold b;rw [add_sub_cancel_left,mul_div_cancel₀ _ hc.ne']
  have h₈ : duration (w.rate (F n) ∘ z n) 0=0 := by simp [duration]
  linarith only [h₄,h₅,h₆,h₇,h₈,neg_abs_le ((d-1)*r)]

theorem expanding_bound (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : w.Valid f) :
    ∃ D : ℝ, ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → w.Quiet g z T → T < D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬∃ z, ClosedOrbit a.1 z a.2 ∧ w.Quiet a.1 z a.2 := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    exact Ultrafilter.eventually_not.mpr (fun hh => w.expanding_impossible h₁ h₂ h₃
      (tendsto_fst.mono_left hl) (tendsto_snd.mono_left hl) hh)
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg z T hz hs => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨z,hz,hs⟩

end Weight
end Chambers.Limit.SaddleProduct