import BendTest261
open Set
noncomputable section
namespace Chambers.Flank
open Chambers.Affine Wheel
variable {r : ℝ} {f g : Coeff} {M : Matrix2} {u p : Plane}
theorem at_scale (hc : r≠0) (h : Tests.At f p) : Tests.At (r • f) p := by
  refine ⟨?_,?_,?_⟩
  · rw [vel,smul_hom,←vel,h.zero,smul_zero]
  · rw [smul_det]; exact mul_pos (sq_pos_of_ne_zero hc) h.det
  let k := clockChange f r hc
  have he : (field (r • f)).trace (k.map p)=k.scale*(field f).trace p := by
    rw [field_trace,field_trace];exact smul_tr _ _ _
  exact h.showUp.map k he
theorem finite_scale (hc : r≠0) (h : (zeros f).Finite) : (zeros (r • f)).Finite := by
  refine h.subset fun p hp => ?_
  change vel (r • f) p=0 at hp
  rw [vel,smul_hom,smul_eq_zero] at hp
  exact hp.resolve_left hc
theorem finite_push (hf : Pushes M u f g) (h : (zeros f).Finite) : (zeros g).Finite := by
  refine (h.image (fun p => act M p+u)).subset ?_
  intro p hp
  obtain ⟨x,rfl⟩ := surj_frame hf p
  exact ⟨x,(frame_zeros hf x).mp hp,rfl⟩
namespace Well
variable (v : Well) (t z s : ℝ)
def stage := Channel.pack (v.line t z s) (v.endA s)
def knob := (v.line t z s).B
def deformed := (v.stage t z s).F (v.knob t z s)

variable {v t z s} {K : Set Plane}
theorem Base.finite (h : v.Base) (t : ℝ) : (zeros (v.F t)).Finite := by
  refine (show ({v.M,v.N,v.pole v.a,v.pole (-v.c)} : Set Plane).Finite by simp).subset ?_
  intro p hp
  rcases h.list hp with rfl|rfl|rfl|rfl <;>simp
theorem Base.mark_index (h : v.Base) (t : ℝ) : 0<det (v.F t) v.M := by
  rw [F,raw,←v.cord.1,sign_det h.unit]
  exact (v.data.indices h.roots _).1

namespace Bend
variable (h : Bend v t z K) (hs : s∈Icc 0 (v.window t z))
include h hs
theorem room : v.Room z s := h.edge.room h.base hs
theorem channel : Channel (v.line t z s) (v.endA s) (v.testZ z s) :=
  (h.base.tested h.gap h.edge hs).1
theorem shape : (v.stage t z s).Base := (h.channel hs).base
theorem narrow : (v.knob t z s)^2<(v.stage t z s).width := (h.channel hs).narrow
theorem agrees : v.deformed t z s=(v.line t z s).make := congrArg Offset.Raw.make (h.channel hs).unpack
theorem pin : (v.tuck t z s).lift v.M=(v.stage t z s).M ∧
    (v.tuck t z s).lift (v.pole v.a)=(v.stage t z s).pole (v.stage t z s).a :=
  (h.base.tested h.gap h.edge hs).2
theorem frame : Pushes (v.tuck t z s).map (v.tuck t z s).offset
    (v.speed z s • v.deformed t z s) (v.tuck t z s).bend := by
  rw [h.agrees hs]
  exact (v.tuck t z s).push (h.room hs).gain (h.room hs).speed
theorem rates (p : Plane) : v.speed z s*tr (v.deformed t z s) ((v.tuck t z s).lift p)=
    tr (v.F t) p+s*(3*v.beam z p-v.weight z) := by
  rw [←smul_tr,←((h.frame hs).eigenvalues _).1,(v.tuck t z s).down (h.room hs).gain (h.room hs).speed]
  exact h.base.rate_bend (h.room hs) p
theorem time : v.speed z s*(v.stage t z s).shiftTime (v.knob t z s) =
    2*(v.window t z-s)*v.weight z := by
  have hv := h.rates hs v.M
  rw [(h.pin hs).1,h.base.mark_beam] at hv
  have he := h.base.weight (h.base.left.trans h.edge.1)
  rw [shift_eq _ (h.shape hs),window,goal,shift_eq v h.base]
  field_simp
  unfold deformed at hv
  linarith only [hv]
theorem saddle (w : v.Fork t) : tr (v.deformed t z s) ((v.stage t z s).pole (v.stage t z s).a)<0 := by
  have hz := h.base.left.trans h.edge.1
  have hv := h.rates hs (v.pole v.a)
  rw [(h.pin hs).2,(h.base.not_beam hz).1,mul_zero,zero_sub] at hv
  apply neg_of_mul_neg_right _ (h.room hs).speed.le
  rw [hv]
  exact add_neg_of_neg_of_nonpos (w.saddle h.base)
    (mul_nonpos_of_nonneg_of_nonpos hs.1 (neg_nonpos.mpr (h.base.weight hz).le))
end Bend
end Well
end Chambers.Flank