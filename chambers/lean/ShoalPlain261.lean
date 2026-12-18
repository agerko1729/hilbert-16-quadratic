import ShoalFloor261
import ReedHeading261

/-! A pair can move downward in A even at an opposite
    double root and an inner fold. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open ChamberTimeIntegral (Column eDir jDir)
open Reed (tilt tilt₀ east_deriv)
theorem tilt_lift (k:Peak v a) (h:Unit a v x):0<Reed.lift a v x ChamberTimeIntegral.eDir:=by
  have he(t:ℝ):decode (tilt v t)=Reed.tiltDrive.shift (decode v) t:=by simp [tilt,decode,Reed.tiltDrive,One.Stable.Drive.shift]
  let m:=a ∘ tilt v
  have hm:m 0=a v:=by simp [m]
  have hh:AnalyticAt ℝ m 0:=(show AnalyticAt ℝ a (tilt v 0) by rw [tilt₀];exact k.smooth).comp
    (by apply ContDiffAt.analyticAt;unfold tilt;fun_prop)
  have hd:=h.2
  rw [dr_eq (k.at_hit h.1).differentiableAt,delta_eq h.1.ray k.eval,sub_eq_zero] at hd
  have hu:=One.Stable.Drive.increases (g:=Reed.tiltDrive) (p:=decode v) (x:=x) hh ⟨k.well.mode.1,k.q⟩
    (by simp [Reed.tiltDrive,One.Stable.Drive.eval]) (by rw [hm,One.Stable.Drive.zero];exact h.1)
    (by rw [hm,One.Stable.Drive.zero];exact hd)
  have hb:= (k.at_hit h.1).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0:ℝ) x).prodMk (east_deriv v)) (by simp)
  apply lt_of_lt_of_eq _ hb.deriv
  simpa only [One.Stable.Drive.gap,←he,D,m,comp_def] using hu


theorem opens_or_unit {l r:ℝ} (k:Spread f u a v x) (hx:x∈Ioo l r):
    (∃ t∈Ioo l r,0<D a (t,v)) ∨ Unit a v x:=by
  by_cases hn:∃ t∈Ioo l r,0<D a (t,v)
  · exact .inl hn
  have hh:IsLocalMax (scalar a v) x:=by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [show scalar a v x=0 from sub_eq_zero.mpr k.hit.fix]
    exact le_of_not_gt fun he=>hn ⟨t,ht,he⟩
  exact .inr ⟨k.hit,(dr_eq (k.frame.at_hit k.hit).differentiableAt).trans hh.deriv_eq_zero⟩
theorem outward_near {X:ℝ→Column} (hc:ContinuousAt (vector ∘ X) 0)
    (hw:High (decode v)) (ho:Outward v (X 0)):
    ∀ᶠ δ in 𝓝 (0:ℝ),Outward v (X δ):=by
  by_cases hn:Wet v
  · exact .of_forall fun _ he=>(he hn).elim
  by_cases he:∃ y,Wall (decode v) y
  swap;exact .of_forall fun _ _ y hy=>(he ⟨_,hy⟩).elim
  obtain ⟨y,hy⟩:=he
  have hg:ContinuousAt (fun t:ℝ=>changeR (decode v) (X t) (-y)) 0:=
    ((hc.snd.fst.mul continuousAt_const).add (hc.snd.snd.fst.mul continuousAt_const)).add hc.snd.snd.snd
  filter_upwards [hg.eventually_lt_const (ho hn y hy)] with t ht _ z hz
  rwa [←hy.unique (hw.well hn) hz]
theorem Floor.plain (h:Floor f u v) (k:Spread f u a v x) (hi:¬circuit (F v)):False:=by
  obtain ⟨l,r,hx,hb⟩:=k.ends
  let X (t:ℝ):Column:=⟨-t,1,0⟩
  have hc:Continuous (vector ∘ X):=by unfold vector X comp;fun_prop
  have he:X 0=eDir:=by simp [X,eDir]
  have ho:Outward v (X 0):=fun _ y hy=>by simpa [he,changeR,eDir] using neg_neg_of_pos hy.1
  have ht:∀ᶠ t in 𝓝 (0:ℝ),Opens a v (vector (X t)) x l r:=by
    rcases opens_or_unit k hx with hp|hp
    · exact .of_forall fun _=>.inl hp
    have hh:=tilt_lift k.frame hp
    rw [←he] at hh
    have hg:Continuous (fun t:ℝ=>Reed.lift a v x (X t)):=
      (fderiv ℝ (D a) (x,v)).continuous.comp (continuous_const.prodMk hc)
    exact (hg.continuousAt.eventually_const_lt hh).mono fun _ hh=>.inr hh
  obtain ⟨t,ht,ho,hg⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    (((outward_near hc.continuousAt k.frame.well ho).and ht).filter_mono nhdsWithin_le_nhds)).exists
  exact h.contradiction k hx hb (d:=vector (X t)) (.inr zero_le_one) rfl (neg_neg_of_pos ht)
    (k.safe_push hi _) hg (ho.frees k.frame.well)
end Chambers.Sct.Jump.Shoal
