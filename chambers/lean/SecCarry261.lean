import SecNodeTurn261
import SecSlopePair261

/-! Open projection of a component to the weak parameters. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Base
variable {P Q : Base} {f g : Coeff}
def Ready (P : Base) := ∃ w : P.Valid,w.path.Works
def Carry (P : Base) (f : Coeff) := ∃ w : P.Valid,w.path.Chooses f

theorem Carry.join (h : P.Carry f) (k : P.Carry g) : JoinedIn U f g := h.choose_spec.unique k.choose_spec

theorem Carry.prepend (h : P.Carry g) (k : JoinedIn U f g) : P.Carry f :=
  ⟨h.choose,h.choose_spec.prepend k⟩

theorem Ready.carry (h : P.Ready) : ∃ f, P.Carry f := by
  obtain ⟨f,hf⟩ := h.choose_spec.chooses
  exact ⟨f,h.choose,hf⟩

theorem Carry.ready (h : P.Carry f) : P.Ready := by
  obtain ⟨w,t,ht,_⟩ := h
  exact ⟨w,t,ht⟩

theorem Carry.near (h : P.Carry f) : ∀ᶠ Q in 𝓝 P,Q.Carry f := by
  obtain ⟨w,t,ht,hk⟩ := h
  have hc : Continuous (fun Q : Base => Q.F t) :=
    SaddleForm.left_cont contW (by unfold B x u;fun_prop)
  have ha : t<P.stop := ht.valid.2
  filter_upwards [w.near,contStop.continuousAt.eventually_const_lt ha,(hc.tendsto P).eventually hk.near,
    (hc.tendsto P).eventually ht.double.near] with Q b hb hh hd
  have hu : t∈b.path.interval := ⟨ht.valid.1,hb⟩
  exact ⟨b,t,Route.ok_of_bands hu (hd (b.sole _).1),hh⟩

theorem Carry.transfer (h : P.Carry f) {W : Set Base} (hw : IsPreconnected W)
    (hh : ∀ R∈W,R.Ready) (hp : P∈W) (hq : Q∈W) : Q.Carry f := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hw
  let a := fun x : W => x.1.Carry f
  have he : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq a).mpr
    intro x
    obtain ⟨b,hb⟩ := (hh x x.2).carry
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hb.near] with y hy
    exact propext ⟨fun h => hb.prepend (h.join hy),fun h => hy.prepend (h.join hb)⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨P,hp⟩ ⟨Q,hq⟩).mp h

theorem carry_line {X : Type*} [TopologicalSpace X] {Z : X → Base} {W : Set X}
    (hw : IsPreconnected W) (hc : ContinuousOn Z W) (hr : ∀ x∈W,(Z x).Ready)
    {x y : X} (hx : x∈W) (hy : y∈W) : (Z x).Carry f ↔ (Z y).Carry f := by
  have kk : ∀ Q∈Z '' W,Q.Ready := by rintro _ ⟨u,hu,rfl⟩;exact hr _ hu
  have hh := hw.image Z hc
  exact ⟨fun h => h.transfer hh kk (mem_image_of_mem _ hx) (mem_image_of_mem _ hy),
    fun h => h.transfer hh kk (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)⟩

end Chambers.SecPair.Base
