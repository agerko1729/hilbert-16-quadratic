import KeelCap261

/-! A cycle passing arbitrarily close to a
    saddle cannot simultaneously limit to a
    regular orbit or to the positive mark. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
theorem fixed_up (he:vel f m=0):compact f (Lift.up m)=0:=by
  have hz:HasDerivAt (fun _:ℝ=>m) (vel f m) 0:=by rw [he];exact hasDerivAt_const _ _
  have hh:Lift.speed m • compact f (Lift.up m)=0:=(Lift.up_rate (f:=f) hz).unique (hasDerivAt_const _ _)
  exact (smul_eq_zero.mp hh).resolve_left (Lift.speed_pos _).ne'
open Limit
variable {ι : Type*} {l : Ultrafilter ι} {H:ι→Coeff} {T:ι→ℝ} {Z:ι→ℝ→Space}
theorem long (hm:Crest v m) (hf:Tendsto H l (𝓝 (F v)))
    (hz:∀ᶠ i in (l:Filter ι),ClosedOrbit (H i) (Z i) (T i))
    (he:Tendsto (fun i=>Z i 0) l (𝓝 (Lift.up m))):Tendsto T l atTop:=by
  obtain ⟨w,hw,hl⟩:=Solution.extract (hz.mono fun _ h=>h.toTrajectory.solution) hf
  have h₀:w 0=Lift.up m:=tendsto_nhds_unique (hl 0) he
  have hi:compact (F v) (w 0)=0:=h₀.symm ▸ fixed_up hm.eval
  have hc:Nonempty (Local.Coordinates (F v) (w 0)):=by
    rw [h₀]
    apply Local.interior_of_hyp ⟨Lift.up_disk _,fixed_up hm.eval⟩ _ _ (Wheel.up_pos m)
    · rw [Lift.affine_up];exact hm.neg.ne
    intro h;rw [Lift.affine_up] at h;exact (hm.neg.not_gt h).elim
  apply tendsto_atTop.mpr
  intro R
  by_contra hn
  have hb:∀ᶠ i in (l:Filter ι),T i≤R:=(Ultrafilter.eventually_not.mpr hn).mono fun _ h=>(lt_of_not_ge h).le
  exact (not_stationary_local (fun _=>hc) hf hz hb hw hl).moving 0 hi

theorem remote (k:Peak v a) (hf:Tendsto H l (𝓝 (F v))) (ht:Tendsto T l atTop)
    (hz:∀ᶠ i in (l:Filter ι),ClosedOrbit (H i) (Z i) (T i) ∧ ∀ t,Z i t∈roof)
    (he:Tendsto (fun i=>Z i 0) l (𝓝 (Lift.up (launch (a v) x)))):¬(x=0 ∨ Hit a v x):=by
  obtain ⟨w,hw,hl⟩:=Solution.extract (hz.mono fun _ h=>h.1.toTrajectory.solution) hf
  have h₀:w 0=Lift.up (launch (a v) x):=tendsto_nhds_unique (hl 0) he
  have hh:limitWithin l H T roof w:=⟨Z,hz,hl⟩
  have hg:=k.well.upper_roof
  obtain ⟨b,hb,hB⟩:=(hh.toOrbit.ends hf ht hg.finite).2
  rintro (rfl|hx)
  · have he:w 0=Lift.up (a v):=by simpa [launch,show ((0,0):Plane)=0 from rfl] using h₀
    have hk:=hw.const_of_zero (s:=0) (he.symm ▸ fixed_up ((Ascend.evalu ..).symm.trans k.eval))
    have hr:Tendsto w atTop (𝓝 (Lift.up (a v))):=by rw [hk,he];exact tendsto_const_nhds
    have hs:=hh.knot hg (k.well.neg_upper) closed_roof hf ht hb hB
    rw [tendsto_nhds_unique hB hr] at hs
    have hd:=(hs.2.2.resolve_right (fun e=>(Wheel.up_pos (a v)).ne' e.1)).2
    rw [Lift.affine_up] at hd
    exact (k.pos.trans_eq (Ascend.determinant ..)).not_gt hd
  obtain ⟨y,S,hy,he⟩:=Lift.of_periodic (f:=F v) hx.periodic
  obtain ⟨t,ht⟩:=he.symm.subset (mem_image_of_mem Lift.up hx.launch_mem)
  have heq:=hw.unique (hy.toTrajectory.solution.shift t) (s:=0) (by simpa using h₀.trans ht.symm)
  have hc:IsClosed (range y):=by rw [he];exact ((Rotation.compact_orbit hx.periodic).image Lift.continuous_up).isClosed
  have hd:∀ᶠ t in atTop,w t∈range y:=by rw [heq];exact Eventually.of_forall fun _=>mem_range_self _
  obtain ⟨u,hu⟩:=hc.mem_of_tendsto hB hd
  exact hy.toTrajectory.moving u (hu.symm ▸ hb.2)

end Chambers.Sct.Jump.Shoal.Keel