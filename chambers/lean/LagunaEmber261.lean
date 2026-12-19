import LagunaForge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
variable {a j:ℝ} {X:Bar}
structure Rime (u v t:ℝ):Prop where
  pos:0<u
  s:t≤0
  start:0<v+t
namespace Rime
variable (h:Rime a j s)
include h
theorem sub (ht:t∈Icc s 0):Rime a j t:=⟨h.pos,ht.2,by linarith only [ht.1,h.start]⟩
theorem slope_pos:0<j:=by linarith only [h.start,h.s]
theorem w:0<1-j*s:=by linarith only [mul_nonpos_of_nonneg_of_nonpos h.slope_pos.le h.s]

theorem floor:0<deck a j s:=by unfold deck;have ha:=h.pos;have hw:=h.w;positivity

theorem form:(rail a j s).base=tag a j (drift a j s):=line h.pos.ne' h.w.ne'
theorem smooth:DifferentiableAt ℝ (rail a j) s:=by
  have he:=h.w.ne';have hv:=mul_ne_zero h.pos.ne' (pow_ne_zero 2 he)
  unfold rail tilt deck;fun_prop
theorem falls (hf:(rail a j s).Twin):rate a j s<0:=by
  have hh:=h.w
  have hu:s*s<1-deck a j s:=hf.1.1.excess
  have he:1<(1-s^2)/deck a j s:=(one_lt_div h.floor).mpr (by linarith only [hu])
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr he)
theorem flux:HasDerivAt (drift a j) (rate a j s) s:=by
  have h₁:=hasDerivAt_id' s
  have h₂:HasDerivAt (fun x:ℝ=>1-j*x) (-j) s:=by simpa using (h₁.const_mul j).const_sub 1
  have hh:=((h₁.const_add j).div h₂ h.w.ne').add
    ((((h₁.const_sub j).const_mul a).mul h₂).div ((h₁.pow 2).const_add 1) (show 1+s^2≠0 by positivity))
  convert hh using 1 <;>try rfl
  unfold rate deck
  simp only [Pi.mul_apply,Pi.pow_apply]
  field_simp [h.pos.ne',h.w.ne'];ring

end Rime
theorem Twin.rime (hh:X.Twin):∃a j,Rime a j X.m ∧ X=rail a j X.m:=by
  obtain ⟨h,hm,hp⟩:=hh
  have hm:=hm.symm
  let a:=(1+X.z*X.m)^2/X.r
  let j:=(X.z-X.m)/(1+X.z*X.m)
  have hr:=h.1.r;have hz:=h.1.z;have he:=h.2
  rw [←hm] at he
  have hw:0<1+X.z*X.m:=by linarith only [hr,he]
  have ha:0<a:=div_pos (sq_pos_of_pos hw) hr
  have hj:0<j:=div_pos (sub_pos.mpr (hp.trans hz)) hw
  have hi:1-j*X.m=(1+X.m^2)/(1+X.z*X.m):=by unfold j;field_simp;ring
  have hg:0<1-j*X.m:=by rw [hi];positivity
  have hk:Bar.tilt j X.m=X.z:=by unfold Bar.tilt;rw [hi];unfold j;field_simp;ring
  have hi':deck a j X.m=X.r:=by unfold deck;rw [hi];unfold a;field_simp [show 1+X.m*X.z≠0 by rw [mul_comm];exact hw.ne']
  have hf:X=rail a j X.m:=by unfold rail;rw [hi',hk];exact Prod.ext rfl (Prod.ext rfl hm.symm)

  have h₂:0<j+X.m:=(div_pos_iff_of_pos_right hg).mp (hz.trans_eq hk.symm)
  exact ⟨a,j,⟨ha,hp.le,h₂⟩,hf⟩
theorem Rime.speed (h:Rime a j s) (hv:(rail a j s).Twin):
    HasDerivAt (base ∘ rail a j ∘ run a j s) (Hold.E 0) 0:=by
  let L:=run a j s
  have hr:HasDerivAt L (1/rate a j s) 0:=d_run
  have hd:HasDerivAt (drift a j ∘ L) 1 0:=by
    have he:HasDerivAt (drift a j) (rate a j s) (L 0):=by rw [show L 0=s from run₀];exact h.flux
    simpa [(h.falls hv).ne] using he.comp _ hr
  have hc:Continuous (fun t:ℝ=>1-j*L t):=by unfold L run;fun_prop
  have ht:1-j*L 0≠0:=by rw [show L 0=s from run₀];exact h.w.ne'
  have he:base ∘ rail a j ∘ run a j s =ᶠ[𝓝 0] fun t:ℝ=>tag a j (drift a j (L t)):=
    (hc.continuousAt.eventually_ne ht).mono fun _ hw=>line h.pos.ne' hw
  have hh:=((hasDerivAt_const (0:ℝ) (a,a*j^2)).prodMk
    ((hasDerivAt_const (0:ℝ) (2*a*j)).prodMk hd)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hu:Hold.E 0=(((0:Plane),(0,1)),0):=by simp [Hold.E,Prod.mk_zero_zero]
  rw [hu]
  exact hh.congr_of_eventuallyEq he
theorem Rime.higher (h:Rime a j s) (hs:s<0) (he:(rail a j s).lava f) (hv:(rail a j s).Twin) (ho:(field f).cycles.encard=1):
    ∃t∈Ioo s 0,(rail a j t).lava f:=by
  let F:=rail a j ∘ run a j s ∘ Neg.neg
  have hz:F 0=rail a j s:=by simp [F,run₀]
  have hh:DifferentiableAt ℝ F 0:=by
    have hu:DifferentiableAt ℝ (rail a j ∘ run a j s) 0:=by
      apply DifferentiableAt.comp _ _ d_run.differentiableAt
      rw [run₀];exact h.smooth
    change DifferentiableAt ℝ ((rail a j ∘ run a j s) ∘ Neg.neg) 0
    apply DifferentiableAt.comp _ _ (hasDerivAt_neg (0:ℝ)).differentiableAt
    simpa using hu
  have hd:HasDerivAt (base ∘ F) (-Hold.E 0) 0:=by
    have hv:=(h.speed hv).scomp_of_eq 0 (hasDerivAt_neg (0:ℝ)) (by simp)
    simpa only [neg_one_smul,comp_assoc] using hv
  have hf:=hv.side.breath (hv.pool he) ho
  have hk:=hv.side.calm hf
  rw [←hv.field] at hk
  have hr:Hold.Isle.Drive (rail a j s).base (- -Hold.E 0):=by
    rw [neg_neg,h.form] at *
    exact hk.drive (pass_tag h.pos)
  have hp:=arcF hr hv hf ho he hz hh hd
  have hk:Continuous (fun x=>run a j s (-x)):=by unfold run;fun_prop
  obtain ⟨t,ht,hf,hh⟩:=(eventually_mem_nhdsWithin.and (hp.and
    ((hk.continuousAt.eventually_lt_const (show run a j s (-0)<0 by simpa [run₀] using hs)).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨run a j s (-t),⟨lt_add_of_pos_right _ (div_pos_of_neg_of_neg (neg_neg_of_pos ht) (h.falls hv)),hh⟩,hf ⟨le_rfl,hh.le⟩⟩

theorem Rime.cool (h:Rime a j s) (he:(rail a j s).lava f) (ho:(field f).cycles.encard=1):Sheet.Flue f:=by
  by_contra hn
  let T:=Icc s (0:ℝ)
  let L:=fun t:T=>rail a j t
  have hl:Continuous L:=continuous_iff_continuousAt.mpr fun t=>(h.sub t.property).smooth.continuousAt.comp continuous_subtype_val.continuousAt
  have hk:CompactSpace T:=isCompact_iff_compactSpace.mp isCompact_Icc
  let V:=L ⁻¹' {X:Bar|X.lava f}
  have hc:IsCompact V:=((closed_lava f).preimage hl).isCompact
  obtain ⟨t,ht,hm⟩:=hc.exists_isMaxOn ⟨⟨s,left_mem_Icc.mpr h.s⟩,he⟩ continuous_subtype_val.continuousOn
  have hp:(rail a j t.val).lava f:=ht
  have hv:=h.sub t.property
  have hz:=hp.twin ho hn (div_pos hv.start hv.w) hv.floor rfl
  obtain ⟨u,hu,he⟩:=hv.higher hz.2.2 hp hz ho
  let w:T:=⟨u,t.property.1.trans hu.1.le,hu.2.le⟩
  exact hu.1.not_ge (hm (show w∈V from he))
end Lagoon.Bar
namespace Sheet
theorem Coal.flue {a:Sheet} (h:a.Coal f) (ho:(field f).cycles.encard=1):Flue f:=by
  obtain ⟨b,hb,he,hf⟩:=h.collision ho
  have hv:b.forge.Twin:=⟨hb.color.1,by unfold forge Lagoon.Bar.m Lagoon.Bar.n Lagoon.Bar.read;rw [he],hb.color.2⟩
  obtain ⟨x,y,hx,hy⟩:=hv.rime
  exact hx.cool (hy ▸ hb.lava hf) ho
theorem Valid.split_flue {a:Sheet} (h:a.Valid) (hs:a.Split) (ht:0≤t) (hp:t^2<4*a.Δ)
    (hj:JoinedIn U f (a.F t)) (hm:(sizes (a.F t) 0).2≠0) (ho:(field f).cycles.encard=1):Flue f:=
  (show a.Coal f from ⟨⟨h,hs⟩,h.split_source hs ht hp hj hm ho⟩).flue ho
end Sheet
end Chambers.Sct.Inlet
