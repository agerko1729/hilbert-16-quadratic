import CrowdPath261
import CrowdCentral261
/-! Projection of a two-cycle component to the weak secant
parameters. Analogous to SecCarry261. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open SecPair.Base
open Chambers.Affine
variable {P Q : SecPair.Base} {f g : Coeff}

theorem Lobe.near (w : Lobe P) : ∀ᶠ Q in 𝓝 P,Lobe Q := by
  have h₁ : Continuous (fun P : SecPair.Base => 4*P.u-P.x^2) := by unfold x u;fun_prop
  have h₂ : Continuous a := by unfold a x u r v SecWeak.A;fun_prop
  have h₃ : Continuous (fun P : SecPair.Base => 1-P.u-P.a) := by unfold a x u r v SecWeak.A;fun_prop
  filter_upwards [h₁.continuousAt.eventually_const_lt (sub_pos.mpr w.definite),
    h₂.continuousAt.eventually_const_lt w.peg,h₃.continuousAt.eventually_const_lt (sub_pos.mpr w.radial)] with Q hh hi hj
  exact ⟨sub_pos.mp hh,hi,sub_pos.mp hj⟩

def Ready (P : SecPair.Base) := ∃w : Lobe P,w.path.Works
def Carry (P : SecPair.Base) (f : Coeff) := ∃ (w : Lobe P) (t : ℝ),w.path.Ok t ∧ JoinedIn U f (P.F t)
theorem Carry.join (h : Carry P f) (k : Carry P g) : JoinedIn U f g := by
  obtain ⟨w,t,ht,hf⟩ := h
  obtain ⟨_,s,hs,hg⟩ := k
  exact hf.trans ((ht.same hs).trans hg.symm)
theorem Carry.prepend (h : Carry P g) (hj : JoinedIn U f g) : Carry P f := by
  obtain ⟨w,t,ht,hg⟩ := h
  exact ⟨w,t,ht,hj.trans hg⟩
theorem Ready.carry (h : Ready P) : ∃f,Carry P f := by
  obtain ⟨w,t,ht⟩ := h
  exact ⟨_,w,t,ht,JoinedIn.refl ht.double.regular⟩
theorem Carry.ready (h : Carry P f) : Ready P := by
  obtain ⟨w,t,ht,_⟩ := h
  exact ⟨w,t,ht⟩
theorem Carry.near (h : Carry P f) : ∀ᶠ Q in 𝓝 P,Carry Q f := by
  obtain ⟨w,t,ht,hk⟩ := h
  have hc : Continuous (fun Q : SecPair.Base => Q.F t) :=
    SaddleForm.left_cont contW (by unfold B x u;fun_prop)
  have ha : t<P.stop := ht.valid.2
  filter_upwards [w.near,contStop.continuousAt.eventually_const_lt ha,(hc.tendsto P).eventually
    (Duet.Hyper.near_join hk.target_mem),(hc.tendsto P).eventually ht.double.near] with Q b hb hh hd
  have hi : t∈b.path.interval := ⟨ht.valid.1,hb⟩
  exact ⟨b,t,CrowdPair.Route.ok_of_bands hi (hd (b.path.rotor _ hi).base),hk.trans hh⟩
theorem Carry.transfer (h : Carry P f) {W : Set SecPair.Base} (hw : IsPreconnected W)
    (hh : ∀Q∈W,Ready Q) (hp : P∈W) (hq : Q∈W) : Carry Q f := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hw
  let a := fun x : W => Carry x.1 f
  have he : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq a).mpr
    intro x
    obtain ⟨b,hb⟩ := (hh x x.2).carry
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hb.near] with y hy
    exact propext ⟨fun h => hb.prepend (h.join hy),fun h => hy.prepend (h.join hb)⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨P,hp⟩ ⟨Q,hq⟩).mp h

theorem carry_line {X : Type*} [TopologicalSpace X] {Z : X → SecPair.Base} {W : Set X}
    (hw : IsPreconnected W) (hc : ContinuousOn Z W) (hr : ∀x∈W,Ready (Z x))
    {x y : X} (hx : x∈W) (hy : y∈W) : Carry (Z x) f ↔ Carry (Z y) f := by
  have kk : ∀ Q∈Z '' W,Ready Q := by rintro _ ⟨u,hu,rfl⟩;exact hr _ hu
  have hh := hw.image Z hc
  exact ⟨fun h => h.transfer hh kk (mem_image_of_mem _ hx) (mem_image_of_mem _ hy),
    fun h => h.transfer hh kk (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)⟩
end Chambers.Fence.Crowd
