import KeelMass261
import CorkLift261

open Set FourCycles ChamberPressure ChamberAscent ChamberLoopBarrier
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (outer)
open ChamberMassBridge
open Chambers.Sct.Inlet.Basin (leave)
noncomputable section
namespace ChamberKeel
variable {p:Params}
def dir (p:Params):Column:=⟨0,1,Z p⟩
namespace Limit
variable (h:Limit p)
include h
theorem factor:2/(1+p.q)≤Z p/(1-p.q)+dA p.q p.A*(Z p/(p.A+Z p))+2/(p.A*(1-p.q)):=by
  have hq:=h.q0
  have hk:0<1-p.q:=by linarith only [h.q1]
  have ha:=zero_lt_one.trans h.large
  unfold Z dA
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity
theorem toll (hl:leave p):D p≤p.α*dA p.q p.A*(Z p/(p.A+Z p)):=by
  have hq:=h.q0
  have hk:0<1-p.q:=by linarith only [h.q1]
  have ha:=zero_lt_one.trans h.large
  have ha':=sub_pos.mpr h.large
  have ht:0<p.θ:=Saddle.theta_pos _ ⟨ha,h.C,hq,sub_pos.mp hk⟩
  have hb:=h.back
  have he:=mul_le_mul_of_nonneg_left h.factor h.alpha
  have hp:=h.zp
  have hh:0≤Z p*((p.A-1)*p.θ/p.q+p.β/(1-p.q)):=by positivity
  have hv:2*p.θ*p.A/(1+p.q)+p.α*(2/(p.A*(1-p.q)))≤2*p.β/(1-p.q):=by
    have hi:2*p.θ*p.A/(1+p.q)≤2*p.θ*p.A/(1-p.q):=div_le_div_of_nonneg_left (by positivity) hk (by linarith only [hq])
    apply le_trans (add_le_add_left hi _)
    field_simp
    unfold leave at hl
    linarith only [hl,mul_pos ha ht]
  unfold D b₁ c₁
  simp only [div_eq_mul_inv] at he hh hv ⊢
  linarith only [he,hh,hv]
theorem pull (c:ChamberRight.Homoclinic p) (hl:leave p)
    {y:ℝ} (hy:Z p≤y) (he:p.R (-y)=0):0<outer c (dir p):=by
  obtain ⟨hp,M,m,d,S,W,I,hm,_⟩:=physical h.toGeneral c
  have hA := hp.1
  have hq:=h.q0
  have hq':p.q<1/2:=by linarith only [h.q1]
  have hv:=h.zp.trans_le hy
  have hS:Z p/(p.A+Z p)*M≤S:=by
    have hz:=h.zp
    have ht:Z p/(p.A+Z p)≤y/(p.A+y):=(div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by linarith only [mul_le_mul_of_nonneg_right hy hA.le])
    exact (mul_le_mul_of_nonneg_right ht hm.le).trans ((pole c hp hq hq' h.large h.C h.alpha W).2 _ hv he).le
  have hk:0<dA p.q p.A:=by
    have hh:0<1-p.q:=by linarith only [hq']
    refine h.dm.trans_le ?_
    unfold dminus dA;gcongr <;>linarith
  have ht:D p*M≤p.α*dA p.q p.A*S:=by
    linarith only [mul_le_mul_of_nonneg_right (h.toll hl) hm.le,
      mul_le_mul_of_nonneg_left hS (mul_nonneg h.alpha hk.le)]
  let u: ChamberCollision.Basic p := ⟨hA,hq,by linarith only [hq']⟩
  have hs := slope_signs hp hq h.large h.C h.alpha (lt_add_of_pos_right _ c.top) c.saddle
  let B := pack c hp (by linarith only [hq]) hs.1
  have hW : Row p.q p.A (E B.f B.g) M m d S := by rwa [B.same]
  have hx:=h.price B.pair c.saddle hW I ht
  obtain ⟨hI,_⟩ := ChamberPhysicalRank.bundle u h.large B W I
  obtain ⟨k,hk,hk'⟩ := ChamberTimeIntegral.unbounded_solo_of_pos (by linarith only [hq]) hp B W.nrm.1 W.ave.1 hI
  have hb := ChamberLoopGeometry.bottom c
  have he:k*p.R (p.A-c.M)*outer c (dir p)=ChamberTimeIntegral.read B (dir p) M m:=by
    unfold outer
    rw [mul_assoc,mul_div_cancel₀ _ hb.ne']
    simpa only [W.nrm.2,W.ave.2] using! (hk' (dir p)).2
  simp only [ChamberTimeIntegral.read,dir,zero_mul,one_mul,zero_add] at he
  apply pos_of_mul_pos_right _ (mul_pos hk hb).le
  unfold dir;rw [he]
  linarith only [hx]
end Limit
end ChamberKeel