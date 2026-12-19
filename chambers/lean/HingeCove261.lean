import HingeShade261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {a b:Coeff}
theorem lin (v:Plane) (f g:Coeff):hom (f+g) v 0=hom f v 0+hom g v 0:=by
  ext <;>simp [hom] <;>ring
theorem Same.step (h:Same f g) (a:Coeff):Same a (a+(g-f)):=by
  intro v
  rw [lin,sub_eq_add_neg,lin,←neg_one_smul ℝ f,smul_hom,neg_one_smul,h,add_neg_cancel,add_zero]
theorem Same.convex (f:Coeff):Convex ℝ {g:Coeff|Same f g}:=by
  intro a ha b hb x y _ _ h v
  rw [lin,smul_hom,smul_hom,←ha v,←hb v,←add_smul,h,one_smul]
def Cove (f a:Coeff):=∀ᶠg in 𝓝 f,g∈U→JoinedIn U g a
theorem Cove.near (h:Cove f a):∀ᶠ g in 𝓝 f,Cove g a:=eventually_eventually_nhds.mpr h
theorem Cove.me (h:Cove f a) (hf:f∈U):JoinedIn U f a:=(mem_of_mem_nhds h) hf
theorem Cove.live (hf:f∈U):Cove f f:=(Duet.Hyper.near_join hf).mono fun _ h _=>h.symm
theorem Cove.pass (h:Cove f a) (ha:JoinedIn U a b):Cove f b:=h.mono fun _ hh hk=>(hh hk).trans ha
theorem Cove.join (h:Cove f a) (k:Cove f b) (hf:Patch f):JoinedIn U a b:=by
  obtain ⟨_,hg,hu,hv⟩:=(hf.shade.and_eventually (h.and k)).exists
  exact (hu hg.1).symm.trans (hv hg.1)

/-- At a tie in the leading terms, lift a nearby regular point within the
affine fiber. Fibers through generic leading terms are full in this ball. -/
theorem Patch.cove (hf:Patch f):∃a,Cove f a:=by
  obtain ⟨r,hr,hsub⟩:=Metric.mem_nhds_iff.mp hf.near
  let B:=Metric.ball f r
  have hb:B∈𝓝 f:=Metric.ball_mem_nhds f hr
  obtain ⟨a,⟨ha,he⟩,ha'⟩:=(hf.shade.and_eventually hb).exists
  let T:=fun g:Coeff=>g+(a-f)
  have ht:Tendsto T (𝓝 f) (𝓝 a):=by
    have hc:Continuous T:=by unfold T;fun_prop
    have hz:T f=a:=by unfold T;abel
    exact hz ▸ hc.tendsto f
  have hw:∀ᶠ g in 𝓝 f,Light g→JoinedIn U g a:=by
    filter_upwards [hb,ht.eventually (Metric.isOpen_ball.mem_nhds ha'),ht.eventually (Duet.Hyper.near_join ha)] with g hg hg' hj hk
    let S:=B∩{u:Coeff|Same g u}
    have hx:g∈S:=⟨hg,fun _=>rfl⟩
    have hy:T g∈S:=⟨hg',he.step g⟩
    have hp:IsPathConnected S:=((convex_ball f r).inter (Same.convex g)).isPathConnected ⟨_,hx⟩
    exact ((hp.joinedIn _ hx _ hy).mono (fun _ h=>hk _ h.2 (hsub h.1))).trans hj.symm
  refine ⟨a,?_⟩
  filter_upwards [hf.near,eventually_eventually_nhds.mpr hw] with g hg hj hu
  obtain ⟨_,hv,hl,hm⟩:=(hg.light.and_eventually (hj.and (Duet.Hyper.near_join hu))).exists
  exact hm.trans (hl hv)

end Chambers.Hinge
