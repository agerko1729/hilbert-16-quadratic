import MarinaGrid261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
open FourCycles Ascend Confinement
open Ascend.Basin.Shove (coeff tilted tippedGap)
variable {y k l r u:ℝ}
namespace Grid
variable (w:Grid f m)
include w
theorem once (hk:k≠0) (hx:x∈hits (field f) m)
    (hs:∀ᶠ r in 𝓝 x,pulse f m k (0,r)≤0)
    (hy:y∈hits (field f) m):y=x:=by
  by_contra hn
  have hr:∀ᶠ r in 𝓝 x,HasRay (field f) m r:=by
    have hh:Continuous (fun r:ℝ=>(((f,m),r),(0:ℝ))):=by fun_prop
    simpa using ((hh.tendsto x).eventually (Basin.Shove.valid w.good.1 hx.1).2)
  have he:∀ᶠ r in 𝓝 x,r≠y ∧ HasRay (field f) m r ∧ (r≠x→pulse f m k (0,r)<0):=by
    filter_upwards [eventually_ne_nhds (Ne.symm hn),hs,hr] with r hy' hr hh
    refine ⟨hy',hh,fun hr' => lt_of_le_of_ne hr fun he=>?_⟩
    rw [pulse_base,mul_eq_zero] at he
    exact (w.now.total hy hx ⟨hh,he.resolve_left hk⟩ hn).elim hy' hr'
  obtain ⟨l,r,⟨hl,hr⟩,he⟩:=mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨a,ha,ha'⟩:=exists_between hl
  obtain ⟨b,hb,hb'⟩:=exists_between hr
  have hu (v) (hv:v∈Icc a b):=he ⟨ha.trans_le hv.1,hv.2.trans_lt hb'⟩
  have hA:=hu a ⟨le_rfl,(ha'.trans hb).le⟩
  have hB:=hu b ⟨(ha'.trans hb).le,le_rfl⟩
  have hz:=w.block hk ha' hb hx (fun _ h=>(hu _ h).2.1) (hA.2.2 ha'.ne) (hB.2.2 hb.ne')
  have hp:=opens w.good.1 hy (w.up _ hy.1.pos) hk
  by_cases hy':y<a
  · have hd:=w.die hy' (fun _ h=>w.less hx ⟨hy.1.pos.trans_le h.1,h.2.trans ha'.le⟩) hk
      ((hp.and (w.section_sign hA.2.1 (hA.2.2 ha'.ne))).mono fun _ h=>mul_neg_of_pos_of_neg h.1 h.2)
    obtain ⟨_,hh,v,hv,h⟩:=(hz.and hd).exists
    exact (hh h).1.not_ge hv.2.le
  have hy'':b<y:=lt_of_not_ge fun hh=>(hu y ⟨le_of_not_gt hy',hh⟩).1 rfl
  have hd:=w.die hy'' (fun _ h=>w.less hy ⟨hB.2.1.pos.trans_le h.1,h.2⟩) hk
    (((w.section_sign hB.2.1 (hB.2.2 hb.ne')).and hp).mono fun _ h=>mul_neg_of_neg_of_pos h.1 h.2)
  obtain ⟨_,hh,v,hv,h⟩:=(hz.and hd).exists
  exact (hh h).2.not_ge hv.1.le
theorem free (h:Tests.Robust f m) (hx:x∈hits (field f) m) (hh:∀ t,(tilted f t).T (1,0)=0):
    deriv (Rock.D (field f) m) x≠0:=by
  intro hd
  obtain ⟨k,hk,hs⟩:=signed w.good.1 hx w.bend hd
  obtain ⟨G,he,hp⟩:=hx.1.orbit w.good.1 (sub_eq_zero.mp hx.2)
  have hm:launch m x∈G∩markRay m:=he.symm ▸ mem_singleton _
  have hu:∀ H,(field f).PeriodicOrbit H→Surrounds H m→G=H:=by
    intro H hH hv
    obtain ⟨u,_,hu,hv'⟩:=launches hH hv
    have ha:=disk_return hH hv w.good.1 w.hor hu (hv' true) _ ⟨hu,le_rfl⟩
    have hb:=periodic_fixed hH hv w.good.1 w.hor hu (hv' true)
    have hh:=w.once hk hx hs ⟨ha,sub_eq_zero.mpr hb⟩
    exact hp.periodic.eq_of_mem hH hm.1 (hh ▸ hv' true)
  have hv:=w.up x hx.1.pos
  have ht:=h G hp.periodic (periodic_inside hp.periodic w.good w.hor hm.1) hu _ hm.1
  obtain ⟨V,hV,W,hW,hVW⟩:=mem_nhds_prod_iff.mp (ChamberInputs.disappears (read w.good.1 hx.1) hs (rise w.good.1 hx hv hk))
  have hnear:=ht.ray hp.periodic hm.1 hv.ne' (inter_mem (Ioi_mem_nhds hx.1.pos) hW)
  have hc:Tendsto (fun t:ℝ=>coeff f (k*t)) (𝓝[<] 0) (𝓝 f):=by
    simpa only [Function.comp_def,mul_zero,Basin.Shove.base_coeff] using
      ((beam_cont (f:=f) |>.comp (show Continuous (fun t:ℝ=>k*t) by fun_prop)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Iio (0:ℝ)))
  have ha:∀ᶠ t in 𝓝[<] (0:ℝ),False:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hV,hc.eventually hnear] with t ht ht' he
    have hz:=stationary w.good.1 (k*t)
    obtain ⟨H,hH,hS,y,⟨hy,hy'⟩,hL⟩:=he ((field_eval ..).symm.trans hz)
    have hf:=periodic_fixed (F:=tilted f (k*t)) hH hS hz (hh _) hy hL
    apply (hVW (show (t,y)∈V ×ˢ W from ⟨ht',hy'⟩) ht).ne
    simp [pulse,tippedGap,hf]
  exact ha.exists.choose_spec
end Grid

end Chambers.Rock.Marina
