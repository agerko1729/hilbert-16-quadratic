import BeaconBox261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
open Ascend Ascend.Basin
variable {Z D n:ℝ}
def quart (p:Params) (y:ℝ):=y^2*(p.C*y^2+p.e*y+p.j-p.A*p.t)+(p.A-1)*p.A*p.t*y+p.q*p.A^2*p.t^2
theorem floor (hl:-(1/2)<q) (hu:q<0) (D Z:ℝ):
    ∃ e∈Ioo (0:ℝ) 1,∀ p:Params,code p∈cage q D Z → ∀ y>0,0<p.R y→e<y:=by
  have ha:∀ᶠ x:ℝ in 𝓝 0,∀v∈cage q D Z,quart (Basin.form v) x<0:=by
    apply cage_compact.eventually_forall_of_forall_eventually
    intro v hv
    obtain ⟨he,h⟩:=cage_base hv
    have hp:0<1+2*v.1.1:=by rw [he];linarith only [hl]
    have hr:ContinuousAt (fun z:ℝ×Patch=>quart (Basin.form z.2) z.1) (0,v):=by
      unfold quart Basin.form Params.t;fun_prop (disch:=positivity)
    have hn:quart (Basin.form v) 0<0:=by
      simp only [quart,Basin.form,Params.t,zero_pow (by norm_num:2≠0),zero_mul,mul_zero,zero_add,add_zero]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (he.symm ▸ hu) (by positivity)) (by positivity)
    exact hr.eventually_lt_const hn
  obtain ⟨l,u,h,hr⟩:=mem_nhds_iff_exists_Ioo_subset.mp ha
  obtain ⟨e,he,hc⟩:=exists_between (lt_min h.2 zero_lt_one)
  rw [lt_min_iff] at hc
  refine ⟨e,⟨he,hc.2⟩,fun p hp y hy hR=>lt_of_not_ge fun hz=>?_⟩
  have hh:=hr ⟨h.1.trans hy,hz.trans_lt hc.1⟩ (code p) hp
  change quart p y<0 at hh
  have :quart p y=y^2*p.R y:=by unfold quart;rw [p.R_expand hy.ne'];field_simp
  rw [this] at hh
  exact hh.asymm (mul_pos (sq_pos_of_pos hy) hR)
theorem Tone.cut (b:Tone p w n) (he:e<p.A) (h:∀y∈Ioc 0 e,w y=0):
    ∃ l L,e≤l ∧ Switches p.A l L w ∧ L<n ∧ ∀y∈Ioc L n,0≤w y:=by
  obtain ⟨l,L,hl,hn,hp⟩:=b.low
  rcases le_total e l with ha|ha
  · exact ⟨l,L,ha,hl,hn,hp⟩
  exact ⟨e,L,le_rfl,⟨hl.lpos.trans_le ha,he,hl.AL,hl.low,fun y hy=>(h y hy).ge,
    fun y hy=>hl.box y ⟨ha.trans hy.1,hy.2⟩,hl.decline.mono (Icc_subset_Icc ha le_rfl)⟩,hn,hp⟩

open ChamberBranches (Bundle)
theorem away (b:Bundle p w l u h) (hy:y≤l):w y=0:=by
  have hx:y∉Ioo l u:=fun h=>hy.not_gt h.1
  rw [←congrFun b.same y,E,b.rise.outside _ hx,b.fall.outside _ hx,sub_self]
theorem start {Γ:Orbit} {c:ChamberRight.Homoclinic p} {P:ℝ→ℝ} (d:ChamberLoopGeometry.Data Γ c)
    (hp:Range p) (hθ:0≤p.θ) (hal:0<p.α) (hr:ReturnAt p.field Γ P s) (hn:deriv P s=1)
    (he:∀y>0,0<p.R y→e<y):∀ y∈Ioc 0 e,diffMass d y=0:=by
  intro y hy
  let i:=ChamberBranches.orbit d hr hn zero_lt_one
  let o:=ChamberBranches.negative_loop d hp.lower hp.upper hθ hal hr hn zero_lt_one
  have hu:=hy.2.trans_lt (he _ o.lo (ChamberLoopGeometry.bottom c))
  have hx:=away i (hu.le.trans (sub_le_sub_left d.bottom.le _))
  have hz:=away o hu.le
  simp only [one_mul] at hx hz
  simp only [diffMass,ChamberAscent.combo,hx,hz,mul_zero,sub_self]

end Chambers.Rock.Beacon
