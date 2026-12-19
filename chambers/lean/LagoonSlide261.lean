import LagoonLevel261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
variable {a j:ℝ}
def run (a j s t:ℝ):=s+t/rate a j s
theorem run₀:run a j s 0=s:=by simp [run]
theorem d_run:HasDerivAt (run a j s) (1/rate a j s) 0:=((hasDerivAt_id' 0).div_const _).const_add s
theorem Span.speed (h:Span a j s):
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
theorem Span.lower (h:Span a j s) (hs:0<s) (hd:0<drift a j s) (ho:(field f).cycles.encard=1)
    (he:(rail a j s).edge f) (hf:(rail a j s).base.first<0):
    ∃t∈Ioo (0:ℝ) s,(rail a j t).edge f:=by
  have hu:=h.form
  have hr:Pressure (rail a j s).base (Hold.E 0):=by
    rw [hu] at hf ⊢
    exact pressure_tag h.pos hd (h.range hs) h.cut hf
  let F:=rail a j ∘ run a j s
  have hz:F 0=rail a j s:=by simp [F,run₀]
  have hh:DifferentiableAt ℝ F 0:=by
    apply DifferentiableAt.comp _ _ d_run.differentiableAt
    rw [run₀];exact h.smooth
  have ht:0<run a j s 0:=by rwa [run₀]
  obtain ⟨t,ht,he,hg⟩:=(eventually_mem_nhdsWithin.and ((arc hr h.clear hf ho he hz hh h.speed).and
    ((d_run.continuousAt.eventually_const_lt ht).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨run a j s t,⟨hg,add_lt_of_neg_right _ (div_neg_of_pos_of_neg ht h.falls)⟩,he ⟨hg.le,le_rfl⟩⟩
theorem Span.slide (h:Span a j s) (hd:0<drift a j s) (ho:(field f).cycles.encard=1)
    (he:(rail a j s).edge f):Sheet.HighHeat f ∨ Sheet.LowHeat f ∨ (3<a ∧ (rail a j 0).edge f):=by
  let T:=Icc (0:ℝ) s
  let L:=fun t:T=>rail a j t
  have hl:Continuous L:=continuous_iff_continuousAt.mpr fun t=>(h.sub t.property).smooth.continuousAt.comp continuous_subtype_val.continuousAt
  have hk:CompactSpace T:=isCompact_iff_compactSpace.mp isCompact_Icc
  let U:=L ⁻¹' {X:Bar|X.edge f}
  have hc:IsCompact U:=(closed f).preimage hl |>.isCompact
  obtain ⟨t,ht,hm⟩:=hc.exists_isMinOn ⟨⟨s,right_mem_Icc.mpr h.s⟩,he⟩ continuous_subtype_val.continuousOn
  have hr:=h.sub t.property
  have hp:(rail a j t.val).edge f:=ht
  have hv:0<drift a j t.val:=hd.trans_le (h.lowering.antitoneOn t.property (right_mem_Icc.mpr h.s) t.property.2)
  rcases (hp.nonpos hr.clear).eq_or_lt with hf|hf
  · exact (hr.heat hf hv hp).imp_right .inl
  rcases hr.s.eq_or_lt with hz|hz
  · rw [←hz] at hp hf hr
    right;right;refine ⟨?_,hp⟩
    by_contra! hh
    rw [hr.form,sign_tag,dry,mul_zero,sub_zero] at hf
    have ha:=h.pos;have hj:=h.j;have ht:=sub_nonneg.mpr hh
    exact hf.not_ge (by positivity)
  obtain ⟨u,hu,he⟩:=hr.lower hz hv ho hp hf
  let w:T:=⟨u,hu.1.le,hu.2.le.trans t.property.2⟩
  exact (hu.2.not_ge (hm (show w∈U from he))).elim
end Lagoon.Bar
end Chambers.Sct.Inlet
