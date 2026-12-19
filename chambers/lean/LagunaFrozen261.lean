import LagunaPolar261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Lagoon (Sec)
variable {a b:Sheet} {c:Sec}
theorem Side.visible (h:b.Side) (hc:c.Fiber b.helm) (hn:b.helm.model.first<0)
    (hf:∃ᶠ a in 𝓝 b,a.Glacier c f) (hm:∀a:Sheet,a.Glacier c f → a.helm.α^2≤b.helm.α^2):b.Ice:=by
  let e:=b.helm
  have hp:0<e.P:=h.good.leading
  have hl:e.Live:=h.live
  have hs:b.sign<0:=h.sign.mp hn
  have ht:Tendsto (fun a:Sheet=>e.time a.helm) (𝓝 b) (𝓝 0):=by
    have h₀:ContinuousAt (fun a:Sheet=>e.time a.helm) b:=(hl.ct e).comp_of_eq chelm.continuousAt rfl
    simpa only [show e.time b.helm=0 from e.time0] using h₀.tendsto
  have hu:∃ᶠ t in 𝓝 (0:ℝ),0≤t ∧ Cut.FreeWall (e.arc t):=by
    apply ht.frequently
    refine hf.mono fun a ha=>⟨hl.later hp (hm _ ha),?_⟩
    rw [((hc.reverse.trans ha.fiber).agree hp.ne' (hl.tz hp.ne' a.helm)).1]
    exact (ha.ice.1.free ha.ice.2.1).mpr ha.ice.2.2
  refine ⟨h,hs,(h.free hs).mp ?_⟩
  rcases Sec.incoming hu with he|he
  · exact e.arc0 hp.ne' ▸ he
  have ht:Cut.Sectorial e.model:=h.sectorial
  have hpass:=hl.pass hp.ne' (h.pressure (h.anchor (h.cold hs)))
  have hh:=Cut.outward.leanPast (fun _ hg=>Hold.out ht hpass hg) ht (e.arc0 hp.ne') (hl.derivative hp.ne') he
  exact ⟨(h.harbor hs).clean (SecWeak.origin ..).2.1 hh,hn⟩
def Frozen (a:Sheet) (f:Coeff):=a.Plateau ∧ a.q<1/2 ∧ a.u=a.v ∧ a.helm.model.first<0 ∧
    ∃ᶠ b in 𝓝 a,b.Ice ∧ b.aimed f
theorem Ice.perch (h:a.Ice) (hf:a.aimed f):∃b:Sheet,b.Frozen f:=by
  let c:=a.helm
  let T:=icebox a f
  have hk:IsCompact T:=(compact_panelSea c).of_isClosed_subset isClosed_closure h.freeze
  have hr:a.Glacier c f:=⟨h,hf,c.self,le_rfl,le_rfl,le_rfl⟩
  have hp:∀b∈T,b.Plateau:=fun _ hy=>plateau_of h.1 (h.freeze hy)
  obtain ⟨b,hb,hm⟩:=hk.exists_isMaxOn ⟨a,subset_closure hr⟩
    (show ContinuousOn (fun b:Sheet=>b.helm.α^2) T from fun _ hy=>((hp _ hy).cα.pow 2).continuousWithinAt)
  have hh:=hp _ hb
  have hu:∃ᶠ y in 𝓝 b,y.Glacier c f:=mem_closure_iff_frequently.mp hb
  have hg:=hh.fiber (hu.mono fun _ h=>h.fiber)
  have hv:=hh.bound_first (hu.mono fun _ h=>h.merit)
  have hs:=hv.trans_lt (h.1.sign.mpr h.2.1)
  rcases hh.2.1.eq_or_lt with he|he
  · have hc:b.q=a.q:=hg.1
    exact ⟨b,hh,hc.trans_lt (h.1.control h.2.1).2,he,hs,hu.mono fun _ h=>⟨h.ice,h.aim⟩⟩
  have hz:b.Side:=⟨(show b.Stair from ⟨he,hh.2.2⟩).valid hh.1,hh.2.2⟩
  have hi:=hz.visible hg hs hu (fun _ he=>hm (subset_closure he))
  have hd:b.helm.d≤c.d:=by
    by_contra! he
    obtain ⟨_,hx,hy⟩:=(hu.and_eventually (hh.cd.eventually_const_lt he)).exists
    exact hy.not_ge hx.time
  have hB:b.Glacier c f:=⟨hi,hi.limit (hu.mono fun _ hx=>hx.aim),hg,hm (subset_closure hr),hd,hv⟩
  obtain ⟨x,hx,hy⟩:=hB.extend;exact (hy.not_ge (hm (subset_closure hx))).elim
end Sheet
end Chambers.Sct.Inlet
