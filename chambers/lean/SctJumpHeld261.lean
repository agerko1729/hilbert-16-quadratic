import SecRecover261
import SctJumpKnot261

/-! A period bound for nonexpanding returns that stay in a fixed
closed region. Expansion of saddles outside the region is unnecessary. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit.AffineLocal
open Chambers.Return
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {z : ι → ℝ → Space} {x : ℝ → Space}


variable {S : Set Space} {p : Space}
def Expands (f : Coeff) (S : Set Space) := leadingTag f≠2 ∧ ∀ p∈S, saddle f p → 0<p.2 → 0<divS f p
theorem expanding_impossible (h₁ : LocalUpper f S) (hn : LocalUpper (-f) S) (h₂ : ¬badInfinity f) (h₃ : Expands f S) (hc : IsClosed S)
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
  have hh : limitWithin l F T S x := ⟨z,hz'.mono fun _ h=>⟨h.1,fun t=>h.2.1 (mem_range_self t)⟩,hx'⟩
  obtain ⟨q,hq,he⟩ := (hh.toOrbit.ends hf ht h₁.finite).2
  have hy (t) : x t∈S := hc.mem_of_tendsto (hx' t) (hz'.mono (fun _ h => h.2.1 (mem_range_self _)))
  have hp := h₃.2 q (hc.mem_of_tendsto he (Eventually.of_forall hy)) (hh.knot h₁ hn hc hf ht hq he)
    (hh.interior h₁ hn hc h₂ h₃.1 hf ht hq he)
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

theorem expanding_bound (h₁ : LocalUpper f S) (hn : LocalUpper (-f) S) (h₂ : ¬badInfinity f) (h₃ : Expands f S) (hc : IsClosed S) :
    ∃ D : ℝ, ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → range z ⊆ S → growth g z T≤1 → T < D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬∃ z, ClosedOrbit a.1 z a.2 ∧ range z ⊆ S ∧ growth a.1 z a.2≤1 := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    exact Ultrafilter.eventually_not.mpr (fun hh => expanding_impossible h₁ hn h₂ h₃ hc
      (tendsto_fst.mono_left hl) (tendsto_snd.mono_left hl) hh)
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg z T hz hr hs => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨z,hz,hr,hs⟩

variable {P : ι→Plane}
def Stays (f:Coeff) (S:Set Space) (m:Plane):=∃ z T,ClosedOrbit f z T ∧
    z 0=Lift.up m ∧ (∀ t,z t∈S) ∧ growth f z T≤1
theorem held (hS : IsClosed S) (hf : Tendsto F l (𝓝 f)) (hs : LocalUpper f S)
    (hn : LocalUpper (-f) S) (hi : ¬badInfinity f) (ha : Expands f S)
    (he : ∀ᶠ i in (l:Filter ι), Stays (F i) S (P i)) :
    ∃ m, Tendsto P l (𝓝 m) ∧ ((vel f m=0 ∧ tr f m=0) ∨
      ∃ G, (field f).PeriodicOrbit G ∧ m∈G) := by
  obtain ⟨z,hz⟩ := he.choice
  obtain ⟨T,hT⟩ := hz.choice
  obtain ⟨D,hD⟩ := expanding_bound hs hn hi ha hS
  have hc' := hT.mono (fun _ h => h.1)
  have hb : ∀ᶠ i in (l:Filter ι), T i∈Icc 0 D := by
    filter_upwards [hT,hf.eventually hD] with i h h' using ⟨h.1.pos.le,(h' _ _ h.1 (by rintro _ ⟨t,rfl⟩;exact h.2.2.1 t) h.2.2.2).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hc'.mono fun _ h => h.toTrajectory.solution) hf
  have hr (he : 0<(x 0).2) : Tendsto P l (𝓝 (affine (x 0))) := by
    refine ((Ridge.affine_cont he).tendsto.comp (hx' 0)).congr' ?_
    filter_upwards [hT] with i hi
    simp only [Function.comp_apply,hi.2.1,Lift.affine_up]
  by_cases he : weak f (x 0)
  · exact ⟨_,hr he.2.1,.inl ⟨(finite_zero he.2.1.ne' he.1.2).2,he.2.2.2⟩⟩
  have hzS:=hS.mem_of_tendsto (hx' 0) (hT.mono fun _ hn=>hn.2.2.1 0)
  have hm := not_stationary_local (fun h => hs.localizes _ ⟨hx.mem 0,h⟩ hzS he)
    hf hc' (hb.mono fun _ h => h.2) hx hx'
  obtain ⟨_,hP⟩ := closed_of_limit hf hc' hb hm hx'
  exact ⟨_,hr (hP.interior 0),.inr ⟨_,hP.projects,mem_range_self 0⟩⟩

end Chambers.Limit.AffineLocal
