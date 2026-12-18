import StrandLink261
import StrandReverse261

/-! Every two-orbit chamber in the normalized
    family reaches the zero-trace wall. A strong
    limit cannot block descent, even at a joint
    return fold, saddle loop and lower collision. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

variable {f:Coeff} {u v:Site} {a:Site→Plane} {x:ℝ}
theorem Floor.forbid (h:Floor f u v) (k:Spread f u a v x) (hd:Down a v x) (hi:circuit (F v)):False:=by
  have he:=contact h k hd hi
  obtain ⟨G,hG,hr⟩:=k.hit.ray.orbit k.frame.eval k.hit.fix
  have hn:=he.2
  rw [dr_eq (k.frame.at_hit k.hit).differentiableAt,Confinement.delta_eq k.hit.ray k.frame.eval,sub_eq_zero] at hn
  have hx:launch (a v) x∈G:=(show launch (a v) x∈G∩markRay (a v) from hG.symm ▸ mem_singleton _).1
  have hw:=k.frame.well
  obtain ⟨m,hm,hc⟩:=hw.curl hi
  obtain ⟨z⟩:=hm.curve hw hc
  obtain ⟨c,y,hh,_,hu⟩:=ChamberEndpointVariation.path hw.mode k.frame.eval (k.frame.tr_neg k.strong)
    k.frame.height (k.frame.surrounds _ hr.periodic) hr hn z
  obtain ⟨p⟩:=make hm hw hh hu.2.1
  rcases p.sides k with hs|hs
  · apply p.positive h k hi hs
    change 0<fderiv ℝ p.gap v (vector ChamberTimeIntegral.jDir)
    rw [p.measure];exact hu.2.2.1.2.1.pos
  obtain ⟨X,hA,h₁,h₂,h₃⟩:=pressure hw hu
  obtain ⟨l,r,hx',hb⟩:=k.ends
  exact p.negative h k hi hs hx' hb X hA h₂ h₃ (.inr (Period.transfer y k.frame k.hit hx hr hn h₁))

theorem Floor.weak (h:Floor f u v):(decode v).α=0:=by
  by_contra he
  have ha:=lt_of_le_of_ne (h.bed.well h.shell').bound.2.2.1 (Ne.symm he)
  obtain ⟨a,x,hk,hd⟩:=h.bed.survives h.shell' ha
  exact h.forbid hk hd ((h.bed.stop h.shell' h.low).resolve_left he)

def WeakGate (f:Coeff):=∃ u v,Bed f u ∧ v∈shell f u ∧ (decode v).α=0
theorem descends (h:Bed f u):WeakGate f:=by
  obtain ⟨u,v,hk⟩:=floor h
  exact ⟨u,v,hk.bed,hk.shell',hk.weak⟩
theorem pair_weak (h:f∈PairModel):WeakGate f:=by
  obtain ⟨u,hu⟩:=model_bed h
  exact descends hu
def WeakJoins:=∀ f g,WeakGate f → WeakGate g → JoinedIn U f g
theorem WeakJoins.pairs (h:WeakJoins):PairsJoin:=fun _ hf _ hg=>h _ _ (pair_weak hf) (pair_weak hg)
end Chambers.Sct.Jump.Wire