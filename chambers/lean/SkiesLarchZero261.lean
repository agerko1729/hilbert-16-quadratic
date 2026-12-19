import SkiesLarchShuttle261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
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

open Birch (pearl pearl_reg shell trace_path site_eq)
variable {a:Price} {F:ℝ→Patch} {V:ℝ→Deck} {T:ℝ}
def Stray (v:Deck) (p:Params):=∃w,v.Placed p w∧¬Coast.Wave.Echo.Summit w
theorem follow (hT:0≤T) (hc:∀t∈Icc 0 T,Deck.Flow V F t)
    (hg:∀t∈Icc 0 T,Sap (V t) (form (F t)))
    (hu:Stray (V 0) (form (F 0))):Stray (V T) (form (F T)):=by
  let G:=fun t=>(V t).pin (form (F t))
  have ht:JoinedIn (Icc 0 T) 0 T:=((convex_Icc (0:ℝ) T:Convex ℝ _).isPathConnected ⟨0,le_rfl,hT⟩).joinedIn _ ⟨le_rfl,hT⟩ _ ⟨hT,le_rfl⟩
  have he:ContinuousOn G (Icc 0 T):=fun t ht=>
    ((hc t ht).pin_cont (hg t ht).proper.2.2.1.ne' (hg t ht).tree.left).continuousWithinAt
  have hk(t)(ht:t∈Icc 0 T):∃w:Trine.Data,w.Roots∧Lifted (-1) w∧G t=(w.f,w.q):=by
    have h:=hg t ht
    obtain ⟨w,hw⟩:=h.proper.install
    exact ⟨_,hw.h,(h.outer hw).lift,hw.pin_eq⟩
  have hl:=trace_path ht he hk
  obtain ⟨u,hu,hh⟩:=hu
  obtain ⟨w,hw⟩:=(hg T ⟨hT,le_rfl⟩).proper.install
  unfold G at hl
  rw [hu.pin_eq,hw.pin_eq,site_eq hu.h,site_eq hw.h] at hl
  exact ⟨w,hw,fun h=>hh (h.prepend hl)⟩
theorem Floor.zero (h:Floor (Stray v) a v p y):grade p=0:=by
  apply le_antisymm _ h.rise
  by_contra! hg
  obtain ⟨T,hT,hv⟩:=Motion.duration (h.shuttle hg)
  have hx:Continuous (fun z:Zone=>(pearl p 1 y (z,T)).1.2.1):=by
    change Continuous (fun z:Zone=>z.1.2.1+T*(-Vale.wind p 1).1);fun_prop
  have hz:(pearl p 1 y ((code p,y),T)).1.2.1<p.A:=by
    change p.A+T*(-Vale.wind p 1).1<p.A
    linarith only [mul_neg_of_pos_of_neg hT (smaller h.tree 1)]
  obtain ⟨z,⟨ht,hl⟩,hs⟩:=mem_closure_iff_nhds.mp h.near _ (hv.and (hx.continuousAt.eventually_lt_const hz))
  let G:=fun t=>(pearl p 1 y (z,t)).1
  have hc:Continuous G:=by
    have hm:Continuous (pearl p 1 y):=continuous_iff_continuousAt.mpr fun u=>(pearl_reg p 1 y u).continuousAt
    exact (hm.comp (continuous_const.prodMk continuous_id)).fst
  have h₀:G 0=z.1:=by simp [G]
  have he(t)(hh:t∈Icc 0 T):Grove v (form (G t))∧Swept G t:=(ht t hh hs hh.1).2
  have ha:=lights hT.le hc (show Sap v (form (G 0)) by rw [h₀];exact hs.glow) he
  have hw:=follow (V:=fun _=>v) hT.le (fun _ _=>⟨continuousAt_const,continuousAt_const,continuousAt_const,hc.continuousAt⟩) ha (by rw [h₀];exact hs.stay)
  have h₁:T∈Icc 0 T:=⟨hT.le,le_rfl⟩
  have hu:Stop (Stray v) a v (form (G T)) (pearl p 1 y (z,T)).2:=⟨(ht T h₁ hs hT.le).1,ha T h₁,hw⟩
  exact hl.not_ge (h.least _ _ hu)
end Chambers.Skies.Median.Haven.Larch