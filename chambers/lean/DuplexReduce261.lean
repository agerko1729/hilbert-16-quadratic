import DuplexStrong261
import DuplexSteer261

/-! After the generic and secant reductions only a positive first
quantity at the active trace wall can require a further comparison. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Branch
open Chambers.Affine
open Node.Elliptic (Usable)
variable {a : Pair} {e : ℝ} {x : Row}

structure Survivor (a : Pair) (e : ℝ) : Prop where
  launch : a.Rider e 1
  simple : Usable (a.form e)
  trace : |a.β|<e
  angle : angularTag (a.form e)=1
  side : a.β<0
  repels : 0<a.quantity

theorem survives_or_reached (h : a.Rider e 1) (hu : Usable (a.form e))
    (he : |a.β|<e) (hj : JoinedIn U (reflect x) (a.form e)) (hi : angularTag (a.form e)=1) :
    (∃ b,ready b x) ∨ Survivor a e := by
  have hh (hv : ∃ᶠ t in 𝓝 (0:ℝ),0<(a.steer t).β ∨ (a.steer t).β<0 ∧ (a.steer t).quantity<0) :
      ∃ b,ready b x := by
    obtain ⟨t,ht,hb,hk,hm,hx⟩ := (hv.and_eventually (h.steer_near hu he)).exists
    have hs := (tags_eq (mk_eq_of_joined hx.joined_subtype)).1.symm.trans hi
    exact ready.of_branch (hj.trans hx) hb (hb.step hk) hs hm ht
  rcases lt_or_ge a.β 0 with hb|hb
  swap
  · refine .inl (hh ?_)
    apply Frequently.filter_mono _ (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    apply Eventually.frequently
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact .inl (add_pos_of_nonneg_of_pos hb ht)
  rcases lt_trichotomy a.quantity 0 with hq|hq|hq
  · exact .inl (ready.of_branch hj h (h.step hu) hi he (.inr ⟨hb,hq⟩))
  · obtain ⟨c,hc,he⟩ := h.toRailData.slope_first hq
    refine .inl (hh ?_)
    have hv : ∀ᶠ t in 𝓝 (0:ℝ),(a.steer t).β<0 := by
      apply (show Continuous (fun t => (a.steer t).β) by unfold Pair.steer;fun_prop).continuousAt.eventually_lt_const
      simpa only [Pair.steer_zero] using hb
    have hh : Tendsto (fun t : ℝ => -c*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using ((show Continuous (fun t : ℝ => -c*t) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    apply hh.frequently
    apply Eventually.frequently
    filter_upwards [hh.eventually hv,eventually_mem_nhdsWithin] with t h₁ h₂
    refine .inr ⟨h₁,?_⟩
    rw [he]
    linarith only [mul_pos (sq_pos_of_ne_zero hc) (show 0<t from h₂)]
  exact .inr ⟨h,hu,he,hi,hb,hq⟩

theorem exhaust (hx : profile x=(1,2,2,0)) (hn : sizes x 0=(1,1)) :
    (∃ b,ready b x) ∨ ∃ a e,Survivor a e ∧ JoinedIn U (reflect x) (a.form e) := by
  let f := reflect x
  have hf := (reflect_U _).mpr x.2.1
  have hr := SecWeak.rotor_flip x.2.2.2.1.1 x.2.2.2.2.1
  have he := (SecWeak.profile_flip _).trans hx
  have ht : 0<tr f 0 := by rw [←flipY_zero,reflect_tr,x.2.2.2.1.2];exact zero_lt_one
  have hN : sizes f 0=(1,1) := by rw [←flipY_zero,←sizes_reflect,hn]
  obtain ⟨a,e,h₁,h₂,h₃,hj⟩ := Adapt.generic hf hr ht he hN
  have htag := (tags_eq (mk_eq_of_joined hj.joined_subtype)).1.symm.trans (congrArg Prod.fst he)
  exact (survives_or_reached h₁ h₂ h₃ hj htag).imp_right (fun h => ⟨a,e,h,hj⟩)
end Chambers.Twin.Branch