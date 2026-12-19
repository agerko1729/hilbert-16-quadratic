import SkiesBirchShuttle261
import SkiesBirchSeat261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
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

variable {a:Price} {F:ℝ→Patch} {T:ℝ}
def Stray (v:Deck) (p:Params):=∃w,v.Installed p w∧¬Jet.Linked w
theorem follow (hT:0≤T) (hc:Continuous F) (hg:∀t∈Icc 0 T,v.Active (form (F t))∧Ember (form (F t)))
    (hu:Stray v (form (F 0))):Stray v (form (F T)):=by
  let G:=fun t=>v.pin (form (F t))
  have ht:JoinedIn (Icc 0 T) 0 T:=((convex_Icc (0:ℝ) T:Convex ℝ _).isPathConnected ⟨0,le_rfl,hT⟩).joinedIn _ ⟨le_rfl,hT⟩ _ ⟨hT,le_rfl⟩
  have he:ContinuousOn G (Icc 0 T):=by
    intro t ht
    obtain ⟨h,e⟩:=hg t ht
    have hf:Deck.Flow (fun _:ℝ=>v) F t:=⟨continuousAt_const,continuousAt_const,continuousAt_const,hc.continuousAt⟩
    exact (hf.pin_cont h.2.2.1.ne' e.left).continuousWithinAt
  have hk(t)(ht:t∈Icc 0 T):∃w:Trine.Data,w.Roots∧Lifted 1 w∧G t=(w.f,w.q):=by
    obtain ⟨h,e⟩:=hg t ht
    obtain ⟨w,hw⟩:=h.install
    exact ⟨_,hw.h,(e.outer hw).lift,hw.pin_eq⟩
  have hl:=trace_path ht he hk
  obtain ⟨u,hu,hh⟩:=hu
  obtain ⟨w,hw⟩:=(hg T ⟨hT,le_rfl⟩).1.install
  unfold G at hl
  rw [hu.pin_eq,hw.pin_eq,site_eq hu.h,site_eq hw.h] at hl
  exact ⟨w,hw,fun h=>hh (h.prepend hl)⟩
theorem Floor.zero (h:Floor (Stray v) a v p y):grade p=0:=by
  apply le_antisymm h.neg
  by_contra! hg
  obtain ⟨i,hi,hy⟩:=exists_between (a.pos.trans_le h.cost.above)
  obtain ⟨T,hT,hv⟩:=Motion.duration (h.shuttle hi hy hg)
  have hx:Continuous (fun z:Zone=>(pearl p i y (z,T)).1.2.1):=by
    change Continuous (fun z:Zone=>z.1.2.1+T*(-Vale.wind p i).1);fun_prop
  have hz:(pearl p i y ((code p,y),T)).1.2.1<p.A:=by
    change p.A+T*(-Vale.wind p i).1<p.A
    linarith only [mul_neg_of_pos_of_neg hT (h.cool.shrink i)]
  obtain ⟨z,⟨ht,hl⟩,hs⟩:=mem_closure_iff_nhds.mp h.near _ (hv.and (hx.continuousAt.eventually_lt_const hz))
  let G:=fun t=>(pearl p i y (z,t)).1
  have hc:Continuous G:=by
    have hm:Continuous (pearl p i y):=continuous_iff_continuousAt.mpr fun u=>(pearl_reg p i y u).continuousAt
    exact (hm.comp (continuous_const.prodMk continuous_id)).fst
  have h₀:G 0=z.1:=by simp [G]
  have he(t)(hh:t∈Icc 0 T):Blaze v (form (G t))∧Swept G t:=(ht t hh hs hh.1).2
  have ha:=lights hT.le hc (show Ember (form (G 0)) by rw [h₀];exact hs.glow) he
  have hw:=follow hT.le hc (fun t hh=>⟨(he t hh).1.act,ha t hh⟩) (by rw [h₀];exact hs.stay)
  have h₁:T∈Icc 0 T:=⟨hT.le,le_rfl⟩
  have hu:Stop (Stray v) a v (form (G T)) (pearl p i y (z,T)).2:=⟨(ht T h₁ hs hT.le).1,ha T h₁,(he T h₁).1.act,hw⟩
  exact hl.not_ge (h.least _ _ hu)
end Chambers.Skies.Median.Haven.Birch