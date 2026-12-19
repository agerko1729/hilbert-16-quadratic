import SkiesAshBloom261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

open Larch (Price Zone Stop Floor Swept)
open Birch (pearl pearl_reg)
variable {a:Price}
def Nurse (f:Coeff) (p:Params):=holds 2 f (tag p)
theorem zero (h:Floor (Nurse f) a v p y):grade p=0:=by
  apply le_antisymm _ h.rise
  by_contra! hg
  obtain ⟨T,hT,hv⟩:=Motion.duration (h.shuttle hg)
  have hx:Continuous (fun z:Zone=>(pearl p 1 y (z,T)).1.2.1):=by
    change Continuous (fun z:Zone=>z.1.2.1+T*(-Vale.wind p 1).1);fun_prop
  have hz:(pearl p 1 y ((code p,y),T)).1.2.1<p.A:=by
    change p.A+T*(-Vale.wind p 1).1<p.A
    linarith only [mul_neg_of_pos_of_neg hT (Larch.smaller h.tree 1)]
  obtain ⟨z,⟨ht,hl⟩,hs⟩:=mem_closure_iff_nhds.mp h.near _ (hv.and (hx.continuousAt.eventually_lt_const hz))
  let G:=fun t=>(pearl p 1 y (z,t)).1
  have hc:Continuous G:=by
    have hm:Continuous (pearl p 1 y):=continuous_iff_continuousAt.mpr fun u=>(pearl_reg p 1 y u).continuousAt
    exact (hm.comp (continuous_const.prodMk continuous_id)).fst
  have h₀:G 0=z.1:=by simp [G]
  have he(t)(hh:t∈Icc 0 T):Grove v (form (G t))∧Swept G t:=(ht t hh hs hh.1).2
  have ha:=Larch.lights hT.le hc (show Sap v (form (G 0)) by rw [h₀];exact hs.glow) he
  have hw:Nurse f (form (G T)):=holds.transport (F:=fun t=>tag (form (G t))) hT.le (by rw [h₀];exact hs.stay)
    (fun t ht=>⟨(tag_ct (ha t ht).tree.toRest.toSun).comp hc.continuousAt,bloom (ha t ht)⟩)
  have h₁:T∈Icc 0 T:=⟨hT.le,le_rfl⟩
  have hu:Stop (Nurse f) a v (form (G T)) (pearl p 1 y (z,T)).2:=⟨(ht T h₁ hs hT.le).1,ha T h₁,hw⟩
  exact hl.not_ge (h.least _ _ hu)

def Bright (p:Params):=0<p.θ∧p.q<1/3
theorem Bright.same (hb:Bright p) (h:v.fit p) {u:Params} (hu:v.fit u):Bright u:=by
  unfold Bright Params.θ Params.k
  rw [←hu.1,←hu.2,h.1,h.2];exact hb
theorem Bright.near (h:Bright p) (he:Sun p):∀ᶠz in 𝓝 (code p),Bright (form z):=by
  have ha:ContinuousAt (fun z:Patch=>(form z).θ) (code p):=by
    have hb:1+2*(code p).1.1≠0:=he.bank.ne'
    have hc:1-(code p).1.1≠0:=he.k_pos.ne'
    simp only [Params.θ,Params.k,Basin.form];fun_prop (disch:=positivity)
  exact (ha.eventually_const_lt h.1).and (((continuousAt_fst (p:=code p)).fst).eventually_lt_const h.2)
structure Graft (v:Deck) (p:Params):Prop where
  tree:Bank p
  act:Proper v p
  sunny:Bright p
  safe:¬circuit (v.rf p)
theorem Graft.grove (h:Graft v p) (hg:0<grade p):Grove v p:=⟨h.tree,h.act,.inr h.sunny,hg⟩
end Chambers.Skies.Median.Haven.Ash