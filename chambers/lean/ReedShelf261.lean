import ReedBias261

/-! The whole sweep up to trace zero
    stays in the simple one-well locus. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
def edge (v:Site):= -(decode v).R (decode v).A
structure Shore (v:Site):Prop where
  well:Well (decode v)
  excess:Excess v
  tall:2<(decode v).A
  dry:Dry v
structure Initial (v:Site):Prop extends Shore v where
  active:0<(decode v).α

theorem deep_excess (hp:deep (decode v)):Excess v:=by
  have hk:=(decode v).k_gt hp.1.2.1.2.1
  have hA:=hp.1.1
  have ht:=hp.1.2.1.2.2.2
  unfold Excess
  linarith only [hp.2,mul_pos (mul_pos (by linarith only [hA]:0<1+(decode v).A) ht)
      (show 0<125*(decode v).k-32 by linarith only [hk])]
theorem first (h:Place v) (hp:deep (decode v)):Initial v:=
  ⟨⟨⟨h.1,deep_bound hp,fun _ hy=>(below h hp hy).le⟩,deep_excess hp,
    (decode v).A_gt hp.1,fun _ hy=>(below h hp hy).ne'⟩,hp.1.2.2.1⟩
theorem Shore.peak (h:Shore v):∃ a,Peak v a:=Jump.peak h.well h.excess
theorem Initial.pos (h:Initial v):0<edge v:= (div_pos_iff_of_pos_right (add_pos one_pos h.well.mode.1)).mp h.active
theorem alpha (v:Site) (x:ℝ):(decode (lane v x)).α=(edge v-x)/(1+(decode v).A):=by
  rw [shifted,One.Stable.Drive.shifted_α,ONE,mul_one,edge,Params.α];ring
theorem Initial.shift (h:Initial v) (ht:x∈Icc 0 (edge v)):Shore (lane v x):=by
  have he:Excess (lane v x):=by
    unfold Excess
    rw [shifted,One.Stable.Drive.shifted_β,ONE,mul_one,One.Stable.Drive.shifted_A,One.Stable.Drive.shifted_θ]
    simp only [drive,mul_zero,add_zero]
    exact h.excess.trans_le (le_add_of_nonneg_right (div_nonneg ht.1 (add_pos one_pos h.well.mode.1).le))
  have ha:0≤(decode (lane v x)).α:=by rw [alpha];exact div_nonneg (sub_nonneg.mpr ht.2) (add_pos one_pos h.well.mode.1).le
  have hq:(decode (lane v x)).angular:=h.well.bound.1
  have hw:Well (decode (lane v x)):=⟨h.well.mode,⟨hq,h.well.bound.2.1,ha,he.le⟩,
    fun y hy=>by rw [value];exact add_nonneg (h.well.opposite _ hy) ht.1⟩
  exact ⟨hw,he,h.tall,ht.1.eq_or_lt.elim (fun e=>by rw [←e,begin];exact h.dry) (drier h.well)⟩
theorem Initial.step (h:Initial v) (ht:x∈Ico 0 (edge v)):Initial (lane v x):=by
  refine ⟨h.shift (Ico_subset_Icc_self ht),?_⟩
  rw [alpha];exact div_pos (sub_pos.mpr ht.2) (add_pos one_pos h.well.mode.1)

theorem Initial.frame (h:Initial v) (hn:¬circuit (F v)):∃a,Frame v a:=by
  obtain ⟨a,ha⟩:=h.toShore.peak
  exact ⟨a,(ha.regular_near h.active).self_of_nhds h.dry hn⟩
theorem Initial.place (h:Initial v):Place v:=by
  obtain ⟨a,ha⟩:=h.toShore.peak
  exact ⟨h.well.mode,a v,ha.height,(sole ha).self_of_nhds h.dry,(Ascend.trace ..).symm.trans_lt (ha.tr_neg h.active)⟩
theorem Initial.near (h:Initial v):∀ᶠ w in 𝓝 v,Initial w:=by
  obtain ⟨a,k⟩:=h.toShore.peak
  have hA:=k.well.mode.1
  have hc:ContinuousAt (fun w:Site=>(1+(decode w).A)*(decode w).θ) v:=
    (continuousAt_const.add continuousAt_snd.fst).mul (at_theta k.q k.well.mode.2.2.2)
  filter_upwards [Fade.dry_near h.well.mode h.dry,k.bound_near h.active,range_near h.well.mode,
    hc.eventually_lt (at_beta k.q hA) h.excess,(at_alpha k.q hA).eventually_const_lt h.active,
    continuousAt_snd.fst.eventually_const_lt (show 2<v.2.1 from h.tall)] with w hd hb hp he ha hA
  exact ⟨⟨⟨hp,hb,fun _ hy=>(other_positive hb hy
    (fun _ hy he=>(hy.not_gt (hd.high hp ((Ascend.evalu ..).symm.trans he))).elim)).le⟩,he,hA,hd⟩,ha⟩

end Chambers.Sct.Jump.Reed
