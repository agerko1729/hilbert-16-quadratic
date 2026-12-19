import InletRed261

/-! Reversing time recovers expanding periodic curves
    provided every reachable finite saddle contracts. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
theorem neg_tag (f:Coeff):leadingTag (-f)=leadingTag f:=by
  simp only [leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient,Pi.neg_apply];ring_nf
theorem neg_div (f:Coeff) (z:Space):Return.divS (-f) z= -Return.divS f z:=by
  simp [Return.divS,Lyap.homD,radial,hom];ring
theorem neg_periodic (h:(field (-f)).PeriodicOrbit K):(field f).PeriodicOrbit K:=by
  obtain ⟨z,hz,hn,⟨T,hT,he⟩,rfl⟩:=h
  let y:=fun u:ℝ=>z (-u)
  refine ⟨y,?_,?_,⟨T,hT,?_⟩,?_⟩
  · intro t
    have hd:HasDerivAt y ((-1:ℝ) • (field (-f)).eval (z (-t))) t:=(hz (-t)).scomp t ((hasDerivAt_id' t).neg)
    rw [field_eval,Node.neg_vel,neg_one_smul,neg_neg,←field_eval] at hd
    exact hd
  · obtain ⟨u,v,he⟩:=hn;exact ⟨-u,-v,by simpa [y] using he⟩
  · intro u;simpa [y,neg_add_rev,neg_add_cancel_left,add_comm,add_left_comm,add_assoc] using (he (-(u+T))).symm
  ext p;constructor
  · rintro ⟨u,rfl⟩;exact ⟨-u,by simp [y]⟩
  rintro ⟨u,rfl⟩;exact ⟨-u,by simp [y]⟩
theorem reverse_bound {z:ℝ→Space} {T:ℝ} {S:Set Space} (hz:ClosedOrbit f z T)
    (he:z 0=Lift.up p) (hs:∀u,z u∈S) (hg:1≤Return.growth f z T):Limit.AffineLocal.Stays (-f) S p:=by
  have hr:=hz.reverse
  rw [neg_one_smul] at hr
  refine ⟨_,T,hr,by simpa using (hz.periodic 0).trans he,fun u=>hs (T-u),?_⟩
  rw [Return.growth,Real.one_le_exp_iff] at hg
  rw [Return.growth,Real.exp_le_one_iff]
  unfold duration
  simp only [comp_apply,neg_div,intervalIntegral.integral_neg,neg_nonpos]
  change 0≤∫u in (0:ℝ)..T,(Return.divS f ∘ z) (T-u)
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  exact hg
namespace Hit
variable {a:Sheet}
open FourCycles.Confinement (delta_eq)
theorem Red.bound {S:Set Space} (h:Red (a.F t) x) (hw:t^2≤4*a.Δ)
    (hf:∀K,(field (a.F t)).PeriodicOrbit K → FourCycles.Surrounds K 0 → Lift.up '' K⊆S):Limit.AffineLocal.Stays (-a.F t) S (peg x):=by
  have hd:=h.up
  have u:=h.1
  have hz:=(field_eval _ _).trans (a.mark t).1
  have hu:FourCycles.Confinement.HasRay (field (a.F t)) 0 x:=u.1
  rw [delta_eq hu hz,sub_nonneg] at hd
  obtain ⟨G,hG,hr⟩:=hu.orbit hz (sub_eq_zero.mp u.2)
  have he:peg x∈G:=launch0 x ▸ (hG.symm.subset (mem_singleton _)).1
  have hh:=hf _ hr.periodic (a.peg_polar hw hr.periodic he).1
  obtain ⟨z,T,hz,hK⟩:=Lift.of_periodic hr.periodic
  obtain ⟨r,ht⟩:=hK.symm.subset (mem_image_of_mem Lift.up he)
  apply reverse_bound (hz.shift r) (by simpa using ht) (fun s=>hh (hK.subset (mem_range_self (s+r))))
  have heq:range (affine ∘ fun s=>z (s+r))=G:=by
    rw [←Wheel.lift_eq hK]
    ext p
    constructor
    · rintro ⟨s,rfl⟩;exact mem_range_self (s+r)
    rintro ⟨s,rfl⟩;exact ⟨s-r,by simp⟩
  rw [←Chambers.Return.multiplier (hz.shift r) (heq.symm ▸ hr)]
  exact hd

end Hit
namespace Sheet
variable {a:Sheet}
def Falling (a:Sheet) (t:ℝ):=(0<a.σ t ∧ a.atTrace a.v t<0) ∨ (a.σ t<0 ∧ a.atTrace a.u t<0)
theorem saddle_neg (hi:0<x) (ht:a.atTrace x t<0):tr (a.F t) (point x)<0:=
  neg_of_mul_neg_left ((a.tr_point t hi.ne').trans_lt ht) hi.le
theorem Falling.passive (h:a.Falling t) (v:a.Valid) (k:a.Inner):∃i,a.Passive t i ∧
    ∀p,vel (a.F t) p=0 → det (a.F t) p<0 → p≠point i → tr (a.F t) p<0:=by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · refine ⟨_,.inl ⟨rfl,h⟩,fun p he hd hn=>?_⟩
    rw [(k.saddles v he hd).resolve_left hn]
    exact saddle_neg (one_pos.trans k.2.2) h'
  refine ⟨_,.inr ⟨rfl,h⟩,fun p he hd hn=>?_⟩
  rw [(k.saddles v he hd).resolve_right hn]
  exact saddle_neg k.1 h'
theorem Valid.contracts (h:a.Valid) {S:Set Space} (hp:∀ p,vel (a.F t) p=0 → det (a.F t) p<0 →
    Lift.up p∈S → tr (a.F t) p<0):Limit.Inlet.Expands (-a.F t) S:=by
  refine ⟨by rw [neg_tag,(h.range t).sector.infty.2.2];norm_num,?_⟩
  intro z hm hz hw
  have he:=finite_zero hw.ne' hz.2.1
  have hd:=(hz.2.2.resolve_right (fun hh=>hw.ne' hh.1)).2
  have hv:radial (-a.F t) z=0:=by
    have hx:=congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')
  rw [Return.divS_affine _ hw.ne',hv,mul_zero,sub_zero,Node.neg_tr]
  rw [Node.neg_vel,neg_eq_zero] at he
  rw [Node.neg_det] at hd
  exact mul_pos hw (neg_pos.mpr (hp (affine z) he.2 hd (by rwa [Lift.up_affine hz.1 hw])))
end Sheet
end Chambers.Sct.Inlet
