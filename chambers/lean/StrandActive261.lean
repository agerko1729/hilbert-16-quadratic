import StrandLever261
import StrandSide261

/-! A surviving sign change has positive room
    inside the window. Only the loop and the
    opposite collision require strict steering. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open ChamberTimeIntegral (eDir jDir)
open ChamberResponse (stationary)
open ChamberEndpointVariation (outer)
variable {f:Coeff} {u v:Site} {a:Site→Plane} {l r x:ℝ} {c:Knot v}
namespace Panel
variable (p:Panel v c)
theorem negative (h:Floor f u v) (k:Spread f u a v x) (hi:circuit (F v)) (hs:p.Meets f u a x (-1))
    (hx:x∈Ioo l r) (hb:Burst a v l r) (X:Column) (hh:X.A<0) (he:outer c X<0)
    (hm:Inward (decode v) X) (ho:Opens a v (vector X) x l r):False:=by
  have ht:0<(-1)*fderiv ℝ p.gap v (vector X):=by rw [p.measure];linarith only [he]
  exact h.contradiction k hx hb hi (d:=vector X) rfl hh (p.shifts k hs ht) ho (hm.frees k.frame.well.mode)

include p in
theorem turned (X:ℝ→Column) (hc:Continuous (vector ∘ X)) (he:outer c (X 0)<0):
    ∃ t>0,outer c (X t)<0:=by
  have hd:Continuous (fun t:ℝ=>fderiv ℝ p.gap v (vector (X t))):=(fderiv ℝ p.gap v).continuous.comp hc
  rw [←p.measure] at he
  obtain ⟨t,ht,h₁⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    ((hd.continuousAt.eventually_lt_const he).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,ht,(p.measure _).symm.trans_lt h₁⟩
include p in
theorem direct (h:Floor f u v) (k:Spread f u a v x) (hd:Down a v x)
    (hb:0<outer c jDir) : ∃ X:Column,X.A<0 ∧ outer c X<0 ∧ Inward (decode v) X:=by
  by_cases he:∃ z,Wall (decode v) z
  swap
  · let X (δ:ℝ):Column:=⟨-δ,0,-1⟩
    have hz:vector (X 0)= -vector jDir:=by simp [X,vector,jDir]
    have ho:outer c (X 0)<0:=by rw [←p.measure,hz,map_neg,p.measure];exact neg_neg_of_pos hb
    obtain ⟨t,ht,hh⟩:=p.turned X (by unfold X vector comp;fun_prop) ho
    exact ⟨X t,neg_neg_of_pos ht,hh,fun _ hz=>(he ⟨_,hz⟩).elim⟩
  obtain ⟨z,hz⟩:=he
  have hu:=lever (h.bed.general h.shell') hz (Down_wall k.frame k.strong hd hz) c
  let X (δ:ℝ):Column:=⟨-δ,-1,δ*(1+stationary (decode v) (-z))-z⟩
  have hh:vector (X 0)= -(vector eDir + z • vector jDir):=by simp [X,vector,eDir,jDir]
  have ho:outer c (X 0)<0:=by
    rw [←p.measure,hh,map_neg,map_add,map_smul,p.measure,p.measure];exact neg_neg_of_pos hu
  obtain ⟨t,ht,ho⟩:=p.turned X (by unfold X vector comp;fun_prop) ho
  refine ⟨X t,neg_neg_of_pos ht,ho,hz.inward k.frame.well ?_⟩
  unfold changeR X;dsimp only;linarith only [ht]
end Panel

theorem contact (h:Floor f u v) (k:Spread f u a v x) (hd:Down a v x) (hi:circuit (F v)):
    Unit a v x:=by
  obtain ⟨c,p,hj,_⟩:=event h.bed h.shell' hi
  rcases p.sides k with hs|hs
  · exact (p.positive h k hi hs hj).elim
  obtain ⟨l,r,hx,hb⟩:=k.ends
  have hmax:IsLocalMax (scalar a v) x:=by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hz:scalar a v x=0:=sub_eq_zero.mpr k.hit.fix
    rw [hz]
    by_contra! he
    obtain ⟨X,h₀,h₁,h₂⟩:=p.direct h k hd (by rw [←p.measure];exact hj)
    exact p.negative h k hi hs hx hb X h₀ h₁ h₂ (.inl ⟨y,hy,he⟩)
  exact ⟨k.hit,(dr_eq (k.frame.at_hit k.hit).differentiableAt).trans hmax.deriv_eq_zero⟩
end Chambers.Sct.Jump.Wire