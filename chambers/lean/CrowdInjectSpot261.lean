import CrowdInjectUndo261
/-! Locate the real direction relative to the saddle and
marked secant in a strong chart. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd.Inject
open Chambers.Affine
open Offset (Raw)
open SecPair.Base
variable {P : SecPair.Base} {p : Raw} {M : Matrix2} {m : Plane} {τ c : ℝ}
def land (P : SecPair.Base) (τ : ℝ) := landing P+P.r*(1+P.u)*τ

structure Location (P : SecPair.Base) (p : Raw) (τ c : ℝ) (M : Matrix2) (m : Plane) : Prop where
  lobe : Lobe P
  model : Model p
  cp : 0<c
  direct : 0<determinant M
  send : Pushes M m (c • boost P τ) p.make

namespace Location
variable (h : Location P p τ c M m)
include h
theorem yr : M.2.2= -P.r*M.1.2 := by
  have he := h.send.angular (P.r,1)
  have hv : ang (c • boost P τ) (P.r,1)=0 := by
    simp [ang,hom,boost,a,d,SecWeak.A];ring
  rw [hv,mul_zero] at he
  have hn := h.model.axis_y he
  simp [act] at hn
  linarith only [hn]

theorem vert : M.1.2≠0 := by
  intro he
  have hn := h.direct
  simp [determinant,wedge,h.yr,he] at hn

theorem xl : M.1.1=c*P.r := by
  apply mul_right_cancel₀ h.vert
  have he := congrArg Prod.snd (h.send.boundary (1,0))
  simp [act,hom,Raw.make,boost,h.yr] at he
  linear_combination he

theorem xr : M.2.1=c*(1-landing P) := by
  apply mul_right_cancel₀ h.vert
  have he := congrArg Prod.snd (h.send.boundary (1,1))
  have hv := congrArg Prod.snd (h.send.boundary (-1,1))
  simp [act,hom,Raw.make,boost,h.yr,h.xl] at he hv
  unfold landing d at *
  linear_combination (he-hv)/2

theorem down : M.1.2<0 := by
  have hn := h.direct
  rw [show determinant M= -M.1.2*(c*denom P) by
    simp [determinant,wedge,h.yr,h.xl,h.xr,denom];ring] at hn
  exact neg_pos.mp (pos_of_mul_pos_left hn (mul_pos h.cp h.lobe.dp).le)

theorem pin : vel p.make m=0 := by
  have he := h.send.forward 0
  have hv : vel (c • boost P τ) 0=0 := by rw [vel,smul_hom,←vel,show vel (boost P τ) 0=0 by simp [vel,hom,boost],smul_zero]
  simpa [act_zero,hv] using he

theorem diff : c*P.r*m.2+M.1.2*m.1= -P.r*M.1.2*c ∧
    c*(1-landing P)*m.2-P.r*M.1.2*m.1= -M.1.2*c*(1+P.r*(1+P.u)*τ) := by
  have he := h.send.derivative 0
  have ha := congrArg (fun A : Matrix2=>A.1.2) he
  have hb := congrArg (fun A : Matrix2=>A.2.2) he
  simp [compose,act,jac,Raw.make,boost,h.xl,h.xr,h.yr] at ha hb
  constructor <;> linarith only [ha,hb]
theorem ycoord : m.2*denom P= -M.1.2*(1+P.r^2+P.r*(1+P.u)*τ) := by
  obtain ⟨ha,hb⟩ := h.diff
  apply mul_left_cancel₀ h.cp.ne'
  unfold denom
  linear_combination P.r*ha+hb

theorem xcoord : m.1*denom P=c*P.r*land P τ := by
  obtain ⟨ha,hb⟩ := h.diff
  apply mul_left_cancel₀ h.vert
  unfold denom land
  linear_combination (1-landing P)*ha-P.r*hb

theorem depth_peg : (act M (1,0)+m).2*denom P= -M.1.2*land P τ := by
  have he := h.ycoord
  simp [act,denom,land] at he ⊢
  linarith only [he]
theorem offset_g : p.g*denom P= -(c*m.2)*P.r*land P τ := by
  have he := (rectangular _).xy h.pin
  change m.1*m.2= -p.g at he
  linear_combination denom P*he-m.2*h.xcoord
end Location

theorem unscale {f g : Coeff} (h : Pushes M 0 f (c • g)) (hc : 0<c) :
    Pushes M 0 (c⁻¹ • f) g := by
  rw [←inv_smul_smul₀ hc.ne' g]
  apply Binest.push_vel h.nonsingular
  intro z
  rw [vel,vel,smul_hom,smul_hom c⁻¹ f,act_scale]
  exact congrArg (c⁻¹ • ·) (h.forward z)

theorem place (w : Lobe P) {k : ℝ} {g : Coeff} (hu : 0<k)
    (h : Doubled g) (hk : Pushes (lift P c) 0 (boost P c) (k • g))
    (a : Pushes M m g p.make) (hd : 0<determinant M) (hp : Model p)
    (hsd : vel g (Wheel.peg 1)=0) (hi : Chambers.det g (Wheel.peg 1)<0) :
    0<P.r ∧ 0<land P c := by
  let A:=lift P c
  have hs : Location P p c k⁻¹ (compose M A) m := by
    refine ⟨w,hp,inv_pos.mpr hu,?_,?_⟩
    · rw [det_comp];exact mul_pos hd (direct w c)
    simpa only [act_zero,zero_add] using (unscale hk hu).comp a
  obtain ⟨hg,hB⟩ := h.chart a hd
  have hy := rotor_high a hd h.rotor
  have ht := h.trace.trans_eq (a.eigenvalues 0).1.symm
  let z:=act M (Wheel.peg 1)+m
  have he : vel p.make z=0 := by rw [a.forward,hsd,act_zero]
  have hh : Chambers.det p.make z<0 := (a.eigenvalues _).2.trans_lt hi
  have hz : 0<z.2 := by
    rcases lt_trichotomy z.2 0 with hn|hn|hn
    · exact (hg.not_gt (hp.forward (Wheel.simple_push a h.simple) (h.full.push a)
        hB.ne' (h.at_mark.push a) hy ht he hh hn)).elim
    · have hw := (rectangular _).xy he
      change z.1*z.2= -p.g at hw
      rw [hn,mul_zero] at hw;linarith only [hw,hg]
    exact hn
  have hh := hs.depth_peg
  rw [act_comp,show act A (1,0)=Wheel.peg 1 by simp [A,lift,act,Wheel.peg]] at hh
  have hl : 0<land P c := pos_of_mul_pos_right (hh ▸ mul_pos hz w.dp) (neg_pos.mpr hs.down).le
  refine ⟨?_,hl⟩
  have hw := hs.offset_g
  have hY : 0<m.2 := by simpa only [act_zero,zero_add] using hy
  have h₁ := mul_neg_of_neg_of_pos hg w.dp
  rw [hw] at h₁
  exact pos_of_mul_neg_right (neg_of_mul_neg_left h₁ hl.le) (neg_nonpos.mpr (mul_pos (inv_pos.mpr hu) hY).le)
theorem right (w : Lobe P) (hc : 0<c) (hb : (lifted w c).path.Ok (rate P c 0)) :
    0<P.r ∧ 0<land P c := by
  let t:=rate P c 0
  have hi := (lifted w c).base t
  exact place w (gain_cost w hc) hb.double (transfer w hc) hi.push hi.direct hi.model
    ((next P c).saddle t) ((lifted w c).post_index t)
end Chambers.Fence.Crowd.Inject
