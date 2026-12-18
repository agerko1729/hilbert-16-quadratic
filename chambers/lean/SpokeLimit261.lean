import SecRecover261
import SpokeEnd261

/-! A period bound for nonexpanding returns that stay in a fixed
closed region. Expansion of saddles outside the region is unnecessary. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit.Localized
open Chambers.Return
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {z : ι → ℝ → Space} {x : ℝ → Space}


variable {S : Set Space} {p : Space}
def Expands (f : Coeff) (S : Set Space) := ∀ p∈S, saddle f p → 0<divS f p
theorem expanding_impossible (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : Expands f S) (hc : IsClosed S)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hz : ∀ᶠ n in (l:Filter ι), ∃ z, ClosedOrbit (F n) z (T n) ∧ range z ⊆ S ∧ growth (F n) z (T n)≤1) : False := by
  have hz' : ∀ᶠ n in (l:Filter ι), ∃ x, ClosedOrbit (F n) x (T n) ∧ range x ⊆ S ∧
      ∀ t∈Icc 0 (T n), duration (divS (F n) ∘ x) t≤0 := by
    filter_upwards [hz] with n h
    obtain ⟨z,hz,hs,he⟩ := h
    obtain ⟨a,ha⟩ := prefix_start ((smooth_divS _).comp hz.toTrajectory.cont)
      (fun t => congrArg (divS _) (hz.periodic t)) hz.pos (Real.exp_le_one_iff.mp he)
    exact ⟨_,hz.shift a,by rintro _ ⟨u,rfl⟩;exact hs (mem_range_self _),ha⟩
  obtain ⟨z,hz'⟩ := hz'.choice
  have hz := hz'.mono fun _ h => h.1
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have hh : limitOrbit l F T x := ⟨z,hz,hx'⟩
  obtain ⟨q,hq,he⟩ := (hh.ends hf ht (simple_finite_fixed h₁ h₂)).2
  have hy (t) : x t∈S := hc.mem_of_tendsto (hx' t) (hz'.mono (fun _ h => h.2.1 (mem_range_self _)))
  have hp := h₃ q (hc.mem_of_tendsto he (Eventually.of_forall hy)) (hh.simple_saddle h₁ h₂ hf ht hx hq he)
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
  obtain ⟨n,⟨hn,_,hprefix⟩,ht,hlo,hhi⟩ := (hz'.and ((ht.eventually (eventually_ge_atTop b)).and
    ((compact_lower hf hz hx' hlow).and (compact_lower hf hz hx' hhigh)))).exists
  have hd := (smooth_divS (F n)).comp hn.toTrajectory.cont
  have h₄ := duration_lower hd hr hlo
  have h₅ := duration_lower hd hb hhi
  have h₆ := hprefix b ⟨hr.trans hb,ht⟩
  have h₇ : c*(b-r)=|(w-1)*r|+1 := by unfold b;rw [add_sub_cancel_left,mul_div_cancel₀ _ hc.ne']
  have h₈ : duration (divS (F n) ∘ z n) 0=0 := by simp [duration]
  linarith only [h₄,h₅,h₆,h₇,h₈,neg_abs_le ((w-1)*r)]

theorem expanding_bound (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : Expands f S) (hc : IsClosed S) :
    ∃ D : ℝ, ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → range z ⊆ S → growth g z T≤1 → T < D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬∃ z, ClosedOrbit a.1 z a.2 ∧ range z ⊆ S ∧ growth a.1 z a.2≤1 := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    exact Ultrafilter.eventually_not.mpr (fun hh => expanding_impossible h₁ h₂ h₃ hc
      (tendsto_fst.mono_left hl) (tendsto_snd.mono_left hl) hh)
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg z T hz hr hs => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨z,hz,hr,hs⟩

def pointed (S : Set Space) (f : Coeff) (p : Space) :=
  ∃ z T, ClosedOrbit f z T ∧ growth f z T≤1 ∧ z 0=p ∧ range z ⊆ S

theorem pointed_limit (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : Expands f S) (hc : IsClosed S)
    (hw : ¬weak f p) (he : ∃ᶠ w : Coeff × Space in 𝓝 (f,p), pointed S w.1 w.2) :
    ∃ z T, ClosedOrbit f z T ∧ z 0=p := by
  obtain ⟨D,hD⟩ := expanding_bound h₁ h₂ h₃ hc
  by_contra hn
  apply he
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  obtain ⟨z,hz⟩ := hh.choice
  obtain ⟨T,hT⟩ := hz.choice
  have hf : Tendsto Prod.fst (l:Filter (Coeff × Space)) (𝓝 f) := continuousAt_fst.tendsto.mono_left hl
  have hp : Tendsto Prod.snd (l:Filter (Coeff × Space)) (𝓝 p) := continuousAt_snd.tendsto.mono_left hl
  have hz := hT.mono fun _ h => h.1
  have hd : ∀ᶠ n in (l:Filter (Coeff × Space)), T n∈Icc 0 D := by
    filter_upwards [hT,hf.eventually hD] with n ht hb
    exact ⟨ht.1.pos.le,(hb _ _ ht.1 ht.2.2.2 ht.2.1).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have h₀ : x 0=p := tendsto_nhds_unique (hx' 0) (hp.congr' (hT.mono fun _ h => h.2.2.1.symm))
  have hm := not_stationary_local (fun hv => simple_coordinates h₁ h₂ ⟨hx.mem 0,hv⟩ (by rwa [h₀])) hf hz (hd.mono fun _ h => h.2) hx hx'
  obtain ⟨P,hP⟩ := closed_of_limit hf hz hd hm hx'
  exact hn ⟨x,P,hP,h₀⟩

end Chambers.Limit.Localized