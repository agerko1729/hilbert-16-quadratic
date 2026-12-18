import AscendDuetReady261

/-! Local uniqueness of the negative detuning chamber at
    a weak pulse. Every strong paired parameter reaches one. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin (model)
open Shelf (Site code shift shift_start works)
variable {p : Params} {m : Plane} {x y : U} {v : Site}

def nearChamber (x : U) : Set Site :=
  {v | Both (param v) ∧ JoinedIn U x.val (model (param v))}
def Touch (x : U) (v : Site) := v∈closure (nearChamber x)
def Contact (x : U) (v : Site) := Touch x v ∧ Ready (param v)
def lowered : Set Site := {v | v.2.2.2<0}
theorem negative (h : Both (param v)) : v∈lowered :=
  ((height_eq h.region.hp).trans (Shelf.height_form v)).symm.trans_lt h.negative

theorem lowered_convex : Convex ℝ lowered := by
  intro u hu w hw a b ha hb hab
  change a*u.2.2.2+b*w.2.2.2<0
  rcases ha.eq_or_lt with ha|ha
  · rw [←ha,zero_mul,zero_add]
    exact mul_neg_of_pos_of_neg (by linarith) hw
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hu) (mul_nonpos_of_nonneg_of_nonpos hb hw.le)

theorem lowering (h : v.2.2.2=0) : Tendsto (Shelf.move v) (𝓝[<] 0) (𝓝 v) := by
  have hh := (shift v).tendsto v.2.2.2
  rw [shift_start,h] at hh
  exact hh.mono_left nhdsWithin_le_nhds

theorem reach_of_near (h : v.2.2.2=0) (hg : ∀ᶠ w in 𝓝 v,w∈lowered → w∈nearChamber x) : Touch x v := by
  apply mem_closure_of_tendsto (lowering h)
  filter_upwards [(lowering h).eventually hg,eventually_mem_nhdsWithin] with t ht hh
  exact ht hh

theorem Contact.beneath (h : Contact x v) : ∀ᶠ w in 𝓝 v,w∈lowered → w∈nearChamber x := by
  obtain ⟨R,hR,hc⟩ := Metric.mem_nhds_iff.mp (h.2.opened)
  let S := Metric.ball v R ∩ lowered
  have hs (u : Site) (hu : u∈S) := (hc hu.1).2 hu.2
  obtain ⟨b,hb,hj⟩ := mem_closure_iff_nhds.mp h.1 _ (Metric.ball_mem_nhds _ hR)
  have h₁ : b∈S := ⟨hb,negative hj.1⟩
  let F := fun w => model (param w)
  have hf : ContinuousOn F S := fun u hu => (works (hs u hu).region.left).continuousWithinAt
  have hg := (((convex_ball v R).inter lowered_convex).isPathConnected ⟨_,h₁⟩).image' hf
  have hP : F '' S⊆U := image_subset_iff.mpr fun w hw => (hs w hw).live
  filter_upwards [Metric.ball_mem_nhds _ hR] with w hw h₂
  have hw : w∈S := ⟨hw,h₂⟩
  have hp := (hg.joinedIn _ (mem_image_of_mem _ h₁) _ (mem_image_of_mem _ hw)).mono hP
  exact ⟨hs w hw,hj.2.trans hp⟩

theorem Contact.persists (h : Contact x v) : ∀ᶠ w in 𝓝 v,w.2.2.2=0 → Contact x w := by
  filter_upwards [eventually_eventually_nhds.mpr h.beneath,h.2.opened] with w hw hs ht
  exact ⟨reach_of_near ht hw,hs.1 ht⟩

theorem Contact.same (h : Contact x v) (g : Touch y v) : JoinedIn U x.val y.val := by
  obtain ⟨b,hb,hj⟩ := mem_closure_iff_nhds.mp g _ h.beneath
  exact (hb (negative hj.1)).2.trans hj.2.symm

theorem walk {S : Set Site} {w : Site} (hs : IsPreconnected S)
    (h : ∀t∈S,Ready (param t)) (hu : v∈S) (hh : Touch x v) (hw : w∈S) :
    Touch x w := by
  let F := fun z : S => Touch x z.val
  have hp : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    by_cases hz : F z
    · have hv : Contact x z.val := ⟨hz,h _ z.2⟩
      filter_upwards [continuousAt_subtype_val.eventually hv.persists] with y hy
      exact propext (iff_of_true (hy (Shelf.grounded (h _ y.2).focus)).1 hz)
    filter_upwards [continuousAt_subtype_val.eventually (isClosed_closure.isOpen_compl.mem_nhds hz)] with y hy
    exact propext (iff_of_false hy hz)
  let := isPreconnected_iff_preconnectedSpace.mp hs
  have he := hp.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (⟨v,hu⟩:S)) (mem_univ (⟨w,hw⟩:S))
  exact he.mp hh

theorem Core.reached (h : Core p m) :
    Contact ⟨model p,h.live⟩ (code (move p 1)) := by
  obtain ⟨b,hb,hd,⟨s⟩⟩ := h.route
  have hr : 0<rise p := div_pos (mul_pos (hb.pitch hd).pole (add_pos zero_lt_one h.pos)) h.pos
  have hv (t : ℝ) (ht : t∈Ico 0 1) : Both (move p t) :=
    ⟨hb.all hd s ⟨_,h.twin⟩ h.back ht,hb.lift hd s h.back _ (Ico_subset_Icc_self ht)⟩
  constructor
  · have hp : Continuous (fun t=>code (move p t)) := by
      simp only [move_eq,code,fit,height,base,Ascend.ceiling,Params.t];fun_prop
    apply mem_closure_of_tendsto ((hp.tendsto 1).mono_left (show 𝓝[<] (1:ℝ)≤𝓝 _ from nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 from zero_lt_one)] with t ht
    have hu := Fence.Two.Crest.line (move_cont p) (a:=0) (b:=t) (by
      rw [uIcc_of_le ht.1.le];exact fun x hx => (hv _ ⟨hx.1,hx.2.trans_lt ht.2⟩).live)
    rw [move_zero] at hu
    change Both (Shelf.form (code _)) ∧ JoinedIn U _ (model (Shelf.form (code _)))
    rw [Shelf.recover]
    exact ⟨hv _ (Ioo_subset_Ico_self ht),hu⟩
  change Ready (Shelf.form (code _))
  rw [Shelf.recover]
  have ht : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨u,a,ha⟩ := hb.banks hd s ht
  have hz : (move p 1).R (move p 1).A=0 := by
    have hh := (hb.pitch hd).joined
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (add_pos zero_lt_one h.pos).ne')
  exact weak_ready ha hz (hb.lift hd s h.back _ ht) (ha.arrival h.toLargerSide hr
    (closure_left zero_lt_one (fun x hx => (hv x hx).1)))

end Chambers.Ascend.Duets
