import InletLight261
import LagoonGlow261

/-! Two possibly multiple returns force an outward return
    at least along arbitrarily small shears. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet}
theorem Inner.near (h:a.Inner):∀ᶠ b in 𝓝 a,b.Inner:=by
  exact (cu.continuousAt.eventually_const_lt h.1).and ((cu.continuousAt.eventually_lt_const h.2.1).and
    (cv.continuousAt.eventually_const_lt h.2.2))
theorem Falling.near (h:a.Falling t):∀ᶠ z:Steps in 𝓝 (a,t),z.1.Falling z.2:=by
  have hs:Continuous (fun z:Steps=>z.1.σ z.2):=by unfold σ;fun_prop
  have hu:Continuous (fun z:Steps=>z.1.atTrace z.1.u z.2):=by unfold atTrace;fun_prop
  have hv:Continuous (fun z:Steps=>z.1.atTrace z.1.v z.2):=by unfold atTrace;fun_prop
  rcases h with ⟨h,k⟩|⟨h,k⟩
  · exact (((hs.continuousAt (x:=(a,t))).eventually_const_lt h).and ((hv.continuousAt (x:=(a,t))).eventually_lt_const k)).mono (fun _ h=>.inl h)
  exact (((hs.continuousAt (x:=(a,t))).eventually_lt_const h).and ((hu.continuousAt (x:=(a,t))).eventually_lt_const k)).mono (fun _ h=>.inr h)
end Sheet
namespace Hit
variable {a:Sheet}
theorem Root.winter (h:Root (a.F t) x) (k:Root (a.F t) y) (he:x<y)
    (v:a.Valid) (ht:t∈v.route.interval) (i:a.Inner) (hh:a.Falling t):False:=by
  have hv:=v.narrow ht
  have hn:¬Red (a.F t) x:=fun e=>(show Sheet.Cold (a,t) from ⟨hv,_,e⟩).exclude ⟨v,i,ht.1,hh⟩
  have hf:∃ᶠ y in 𝓝[>] x,D (a.F t,y)≤0:=by
    intro hu;apply hn;exact ⟨h,hu.mono (fun _ h=>lt_of_not_ge h)⟩
  have hz:∀ᶠ y in 𝓝[>] x,D (a.F t,y)≠0:=(h.isolated v ht).filter_mono (nhdsWithin_mono _ (fun _ h=>ne_of_gt h))
  obtain ⟨z,hz,h0,hxy⟩:=(hf.and_eventually (hz.and (show ∀ᶠ u in 𝓝[>] x,u∈Ioo x y from Ioo_mem_nhdsGT he))).exists
  have hs:∀u∈Icc z y,Ready (a.F t,u):=fun u hu=>k.shelf hv.le _ ⟨(h.radius.trans hxy.1).trans_le hu.1,hu.2⟩
  have ha:∀ᶠ g in 𝓝 (a.F t),∀u∈Icc z y,Ready (g,u):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro p hp;exact (regular (hs p hp) (a.mark _).1).2
  have hb:∀ᶠ g in 𝓝 (a.F t),D (g,z)<0:=
    (((regular (hs z ⟨le_rfl,hxy.2.le⟩) (a.mark _).1).1.continuousAt).comp (f:=fun g:Coeff=>(g,z)) (continuousAt_id.prodMk continuousAt_const)).eventually_lt_const
      (lt_of_le_of_ne hz h0)
  have hi:∀ᶠ u in 𝓝 t,u∈v.route.interval ∧ a.Falling u:=
    (show ∀ᶠ u in 𝓝 t,u∈v.route.interval from isOpen_Ioo.mem_nhds ht).and (((continuous_const.prodMk continuous_id).tendsto _).eventually hh.near)
  obtain ⟨u,hk,⟨hu,hh⟩,hs,he⟩:=((rising_sign k.tipped k.2).1.and
    ((hi.and ((a.continuous.tendsto _).eventually (ha.and hb))).filter_mono nhdsWithin_le_nhds)).exists
  exact (show Sheet.Cold (a,u) from ⟨v.narrow hu,last (a.mark u).1 hxy.2 he.le hk hs⟩).exclude ⟨v,i,hu.1,hh⟩
end Hit
namespace Sheet
variable {a:Sheet}
theorem Falling.thin (hh:a.Falling t) (v:a.Valid) (i:a.Inner) (ht:t∈v.route.interval):noPair (a.F t):=by
  rintro G ⟨hg,hgs⟩ H ⟨hH,hhs⟩
  obtain ⟨x,h⟩:=v.route.crossing ht hg hgs
  obtain ⟨y,k⟩:=v.route.crossing ht hH hhs
  have a' := (Hit.periodic (v.narrow ht).le h.positive hg h.rim.1).1
  have b' := (Hit.periodic (v.narrow ht).le k.positive hH k.rim.1).1
  rcases lt_trichotomy y x with he|he|he
  · exact (b'.winter a' he v ht i hh).elim
  · subst y;exact hg.eq_of_mem hH h.rim.1 k.rim.1
  exact (a'.winter b' he v ht i hh).elim
end Sheet
end Chambers.Sct.Inlet
