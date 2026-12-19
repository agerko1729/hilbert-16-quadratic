import TridentUniform261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles (Params Loop)
open ChamberFlightRadius (euclid)
open ChamberFlightPeriod (offset)
open Ascend.Basin (Area code form Patch Parcel)
variable {p:Params} {m:Plane} {r:ℝ}

open FourCycles.Saddle (TwoArcs)
open ChamberPeriodicLimit (first traversal_first)
open ChamberFlightRadius (diameterPair)
open ChamberFlightConvergence (ordered_iff traversal_eq)
structure Sound (p:Params) (m:Plane):Prop extends Area p where
  dn:p.q<0
  mark:p.field.eval m=0
  det:0<p.field.det m
  up:0<m.2
theorem Sound.separate (h:Sound p m) {d:ℝ} (hd:0<d):
    ∃ a>0, ∀ᶠ w:Patch×Plane in 𝓝 (code p,m), (form w.1).field.eval w.2=0 →
    ∀ Γ,(form w.1).field.PeriodicOrbit Γ → (p.field.trace m=0 → diameterPair Γ d) →
      ∀ z∈Γ,a≤euclid (z-w.2):=
  ChamberFlightRadius.uniform (fun w:Patch×Plane=>form w.1) Prod.snd (code p,m)
    continuousAt_fst.snd.fst continuousAt_fst.fst.fst continuousAt_fst.fst.snd
    continuousAt_fst.snd.snd.fst continuousAt_snd h.mark h.det hd

def Bounded (p:Params) (m:Plane) := ∀ d:ℝ,0<d →
   ∃ (K:Set Plane) (T:ℝ), IsCompact K ∧ ∀ᶠ w:Patch×Plane in 𝓝 (code p,m),
    ∀ (L:Loop (form w.1).field) (P:ℝ → ℝ) (u:ℝ),
    first L → FourCycles.ReturnAt (form w.1).field (range L.z) P u → deriv P u≤1 →
    (form w.1).field.eval w.2=0 → FourCycles.Surrounds (range L.z) w.2 →
    diameterPair (range L.z) d → range L.z ⊆ K ∧ L.T≤T
theorem Sound.positive (h:Sound p m) (hg:0<G p):Bounded p m:=by
  intro d hd
  obtain ⟨a,ha,hsep⟩:=h.separate hd
  obtain ⟨K,B,hK,hB,hpack⟩:=pack h.toArea h.dn
  obtain ⟨t,ht,htest⟩:=uniformTest h.toArea h.dn hK
    (fun _ => slow h.toArea h.dn hg h.mark h.up h.det ha)
  refine ⟨K,2*t⁻¹*B^2/t,hK,?_⟩
  filter_upwards [continuousAt_fst.eventually hpack,htest,hsep,
    continuousAt_snd.snd.eventually_const_lt h.up,continuousAt_fst.eventually (vicinity h.toArea h.dn)]
      with w hw ht' hs hy hi L P u hL hP hu he hm hx
  have hreg:=(hi.1).hp
  obtain ⟨e⟩:=FourCycles.Saddle.nonempty_twoArcs_of_range hreg.1 hreg.2.2.2 L hy hm
  have hgood:=FourCycles.enclosed_good hm he
  have hj:=hw w.2 L hgood hy hm e.pos
  have hc:=hs he _ hP.periodic (fun _=>hx)
  refine ⟨fun z hz=>(hj z hz).1,?_⟩
  have hk:=(traversal_eq hL (traversal_first e) rfl).1
  change L.T=e.c-e.a at hk
  rw [hk,le_div_iff₀ ht,mul_comm (e.c-e.a)]
  apply deadline e hreg ((ordered_iff (s:=false) e hreg hP).mp hu) (inv_nonneg.mpr ht.le)
    hB.le (fun z hz=>(hj z hz).2.2)
  rintro _ ⟨u,rfl⟩
  obtain ⟨hk,hy,_⟩:=hj _ (mem_range_self u)
  exact ht' _ hk ⟨(e.pos u).le,hy.le,hc _ (mem_range_self u)⟩
end Chambers.Trident