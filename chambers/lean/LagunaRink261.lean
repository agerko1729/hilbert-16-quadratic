import LagunaBackward261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
variable {a j:ℝ}
theorem Cold.speed (h:Cold a j s):
    HasDerivAt (base ∘ rail a j ∘ run a j s) (Hold.E 0) 0:=by
  let L:=run a j s
  have hr:HasDerivAt L (1/rate a j s) 0:=d_run
  have hd:HasDerivAt (drift a j ∘ L) 1 0:=by
    have he:HasDerivAt (drift a j) (rate a j s) (L 0):=by rw [show L 0=s from run₀];exact h.flux
    simpa [h.falls.ne] using he.comp _ hr
  have hc:Continuous (fun t:ℝ=>1-j*L t):=by unfold L run;fun_prop
  have ht:1-j*L 0≠0:=by rw [show L 0=s from run₀];exact h.w.ne'
  have he:base ∘ rail a j ∘ run a j s =ᶠ[𝓝 0] fun t:ℝ=>tag a j (drift a j (L t)):=
    (hc.continuousAt.eventually_ne ht).mono fun _ hw=>line h.pos.ne' hw
  have hh:=((hasDerivAt_const (0:ℝ) (a,a*j^2)).prodMk
    ((hasDerivAt_const (0:ℝ) (2*a*j)).prodMk hd)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hu:Hold.E 0=(((0:Plane),(0,1)),0):=by simp [Hold.E,Prod.mk_zero_zero]
  rw [hu]
  exact hh.congr_of_eventuallyEq he
theorem Cold.higher (h:Cold a j s) (hs:s<0) (he:(rail a j s).spark f) (hf:(rail a j s).base.first<0):
    ∃t∈Ioo s 0,(rail a j t).spark f:=by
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
    have hv:=h.speed.scomp_of_eq 0 (hasDerivAt_neg (0:ℝ)) (by simp)
    simpa only [neg_one_smul,comp_assoc] using hv
  have hp:=arcB (show Pressure (rail a j s).base (- -Hold.E 0) by rw [neg_neg];exact h.press hs hf) h.frost hf he hz hh hd
  have hk:Continuous (fun x=>run a j s (-x)):=by unfold run;fun_prop
  obtain ⟨t,ht,hf,hh⟩:=(eventually_mem_nhdsWithin.and (hp.and
    ((hk.continuousAt.eventually_lt_const (show run a j s (-0)<0 by simpa [run₀] using hs)).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨run a j s (-t),⟨lt_add_of_pos_right _ (div_pos_of_neg_of_neg (neg_neg_of_pos ht) h.falls),hh⟩,hf ⟨le_rfl,hh.le⟩⟩
theorem Cold.way (h:Cold a j s) (hf:(rail a j s).base.first<0) (he:(rail a j s).spark f):(rail a j 0).spark f:=by
  let T:=Icc s (0:ℝ)
  let L:=fun t:T=>rail a j t
  have hl:Continuous L:=continuous_iff_continuousAt.mpr fun t=>(h.sub t.property).smooth.continuousAt.comp continuous_subtype_val.continuousAt
  have hk:CompactSpace T:=isCompact_iff_compactSpace.mp isCompact_Icc
  let V:=L ⁻¹' {X:Bar|X.spark f}
  have hc:IsCompact V:=((closed_spark f).preimage hl).isCompact
  obtain ⟨t,ht,hm⟩:=hc.exists_isMaxOn ⟨⟨s,left_mem_Icc.mpr h.s⟩,he⟩ continuous_subtype_val.continuousOn
  have hp:(rail a j t.val).spark f:=ht
  rcases t.property.2.eq_or_lt with hz|hz
  · rwa [hz] at hp
  obtain ⟨u,hu,he⟩:=(h.sub t.property).higher hz hp (h.merit hf t.property)
  let w:T:=⟨u,t.property.1.trans hu.1.le,hu.2.le⟩
  exact (hu.1.not_ge (hm (show w∈V from he))).elim
def Link (f:Coeff):=∃a j,3<a ∧ 0<j ∧ (rail a j 0).spark f
end Lagoon.Bar
namespace Sheet
theorem Flue.link (h:Flue f):Lagoon.Bar.Link f:=by
  obtain ⟨a,ha,hf⟩:=h
  obtain ⟨b,hb⟩:=ha.perch hf
  let X:=b.forge
  obtain ⟨hc,hneg⟩:=hb.1.color
  have he:X.m=X.n:=by unfold X forge Lagoon.Bar.m Lagoon.Bar.n Lagoon.Bar.read;rw [hb.2.2.1]
  have hs:X.m^2<1/2:=by
    have hh:X.m*X.n=b.q*(1-b.w):=hb.1.area
    rw [←he] at hh
    linarith only [hh,hb.2.1,mul_pos hb.1.1.1 hb.1.wp]
  have hz:X.base.first<0:=(congrArg Base.first hb.1.common).trans_lt hb.2.2.2.1
  obtain ⟨z,j,hd,ht⟩:=Lagoon.Bar.polar hc hneg he hs hz
  exact ⟨z,j,hd.a,hd.slope_pos,hd.way (ht ▸ hz) (ht ▸ hb.spark)⟩
end Sheet
end Chambers.Sct.Inlet
