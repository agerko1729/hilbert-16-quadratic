import SecPrefix261
import SecEndpoint261

/-! A nonexpanding periodic orbit cannot acquire infinite
period if the divergence is strictly positive at every
saddle. The argument uses only compact time intervals on
the trajectory obtained by extraction at a maximizing phase. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
open Chambers.Return
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {z : ι → ℝ → Space} {x : ℝ → Space}

theorem divergence_cont : Continuous (fun w : Coeff × Space => divS w.1 w.2) := by
  unfold divS Lyap.homD radial hom;fun_prop

theorem compact_lower (hf : Tendsto F l (𝓝 f))
    (hz : ∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (z n) (T n))
    (hx : ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t)))
    {a b c : ℝ} (h : ∀ t∈Icc a b, c<divS f (x t)) :
    ∀ᶠ n in (l:Filter ι), ∀ t∈Icc a b, c≤divS (F n) (z n t) := by
  by_contra hn
  have hh := Ultrafilter.eventually_not.mpr hn
  push Not at hh
  obtain ⟨u,hu⟩ := hh.choice
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map u) (hu.mono fun _ h => h.1)
  have he := Solution.moving_time (hz.mono fun _ h => h.toTrajectory.solution) hf
    (show Tendsto u l (𝓝 t) from ht') (hx t)
  have hv := (divergence_cont.tendsto (f,x t)).comp (hf.prodMk_nhds he)
  exact (h t ht).not_ge (le_of_tendsto hv (hu.mono fun _ h => h.2.le))

def ExpandingSaddles (f : Coeff) := ∀ p, saddle f p → 0<divS f p

theorem expanding_impossible (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) (h₃ : ExpandingSaddles f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hz : ∀ᶠ n in (l:Filter ι), ∃ z, ClosedOrbit (F n) z (T n) ∧ growth (F n) z (T n)≤1) : False := by
  have hz' : ∀ᶠ n in (l:Filter ι), ∃ x, ClosedOrbit (F n) x (T n) ∧
      ∀ t∈Icc 0 (T n), duration (divS (F n) ∘ x) t≤0 := by
    filter_upwards [hz] with n h
    obtain ⟨z,hz,he⟩ := h
    exact nonexpanding hz he
  obtain ⟨z,hz'⟩ := hz'.choice
  have hz := hz'.mono fun _ h => h.1
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have hh : limitOrbit l F T x := ⟨z,hz,hx'⟩
  obtain ⟨q,hq,he⟩ := (hh.ends hf ht (finite_fixed h₁ h₂)).2
  have hp := h₃ q (hh.end_saddle h₁ h₂ hf ht hx hq he)
  obtain ⟨c,hc,hc'⟩ := exists_between hp
  obtain ⟨a,ha⟩ := eventually_atTop.mp (he.eventually ((smooth_divS f).continuousAt.eventually_const_lt hc'))
  let r := max 0 a
  have hr : 0≤r := le_max_left ..
  obtain ⟨w,hw⟩ := (disk_compact.image (smooth_divS f)).bddBelow
  have hlow : ∀ t∈Icc 0 r, w-1<divS f (x t) :=
    fun t _ => (sub_lt_self w one_pos).trans_le (hw (mem_image_of_mem _ (hx.mem t)))
  let b := r+(|(w-1)*r|+1)/c
  have hb : r≤b := le_add_of_nonneg_right (by positivity)
  have hhigh : ∀ t∈Icc r b, c<divS f (x t) := fun t h => ha t ((le_max_right ..).trans h.1)
  obtain ⟨n,⟨hn,hprefix⟩,ht,hlo,hhi⟩ := (hz'.and ((ht.eventually (eventually_ge_atTop b)).and
    ((compact_lower hf hz hx' hlow).and (compact_lower hf hz hx' hhigh)))).exists
  have hd := (smooth_divS (F n)).comp hn.toTrajectory.cont
  have h₄ := duration_lower hd hr hlo
  have h₅ := duration_lower hd hb hhi
  have h₆ := hprefix b ⟨hr.trans hb,ht⟩
  have h₇ : c*(b-r)=|(w-1)*r|+1 := by unfold b;rw [add_sub_cancel_left,mul_div_cancel₀ _ hc.ne']
  have h₈ : duration (divS (F n) ∘ z n) 0=0 := by simp [duration]
  linarith only [h₄,h₅,h₆,h₇,h₈,neg_abs_le ((w-1)*r)]

theorem expanding_bound (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) (h₃ : ExpandingSaddles f) :
    ∃ D : ℝ, ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → growth g z T≤1 → T < D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬∃ z, ClosedOrbit a.1 z a.2 ∧ growth a.1 z a.2≤1 := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    exact Ultrafilter.eventually_not.mpr (fun hh => expanding_impossible h₁ h₂ h₃
      (tendsto_fst.mono_left hl) (tendsto_snd.mono_left hl) hh)
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg z T hz hs => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨z,hz,hs⟩

end Chambers.Limit
