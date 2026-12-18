import Dulac261
import PivotFinite261
import PivotRay261
import FourCycles.NestAnnulus

/-! A strict one-way cut through the compactified disk. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Dulac
open FourCycles (wedge)
open Angle (along)

variable {f : Coeff} {v : Plane} {p : Space}

theorem cut_rate {z : ℝ → Space} {u : Space} {t : ℝ} (h : HasDerivAt z u t) (v : Plane) :
    HasDerivAt (cut v ∘ z) (cut v u) t :=
  (Lyap.Wrate h).add (((Lyap.Xrate h).const_mul _).add ((Lyap.Yrate h).const_mul _))

theorem cross_rate (f : Coeff) (p : Space) (v : Plane) :
    cut v (compact f p) = along v (hom f p.1 p.2) - radial f p * cut v p := by
  unfold cut along compact; dsimp only; ring

namespace Certificate
variable (C : Certificate f) {N : Network f} {z : ℝ → Space} {T : ℝ}

def L (p : Space) := -C.beta * cut C.v p

theorem L_cont : Continuous C.L := by unfold L cut along; fun_prop

theorem crosses (hp : p ∈ disk) (he : C.L p = 0) : 0 < C.L (compact f p) := by
  have hz : cut C.v p = 0 := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr C.ne)
  have hn : p.1 ≠ 0 := by
    intro h
    simp [cut,along,h] at hz
    have := hp.1
    simp [h,hz] at this
  have h := C.strict _ hn
  rw [phi,hz,zero_mul,zero_add] at h
  simp only [L,cross_rate,hz,mul_zero,sub_zero,neg_mul]
  exact neg_pos.mpr h

theorem rate (h : Trajectory f z) (t : ℝ) :
    HasDerivAt (C.L ∘ z) (C.L (compact f (z t))) t :=
  (cut_rate (h.ode t) C.v).const_mul (-C.beta)

theorem sided : N.Sided C.L := by
  apply N.sided_of_up (fun _ _ => C.L_cont.continuousAt)
  · intro p hp he
    obtain ⟨hm,hz,_⟩ := N.isSaddle hp
    have hh := C.crosses hm he
    simp [hz,L,cut,along] at hh
  · exact fun _ _ _ h t => (C.rate h.orbit t).differentiableAt
  · intro a b z h t ht
    rw [(C.rate h.orbit t).deriv]
    exact C.crosses (h.orbit.mem t) ht

theorem same {p q : Space} (h : 0 < C.L p * C.L q) : 0 < cut C.v p * cut C.v q := by
  have he : C.L p * C.L q = C.beta^2 * (cut C.v p * cut C.v q) := by unfold L; ring
  rw [he] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

theorem network_side {p q : Space} (hp : p ∈ N.support) (hq : q ∈ N.support) :
    0 < cut C.v p * cut C.v q := by
  apply C.same
  rcases C.sided (N:=N) with h|h
  · exact mul_pos (h _ hp) (h _ hq)
  · exact mul_pos_of_neg_of_neg (h _ hp) (h _ hq)

theorem periodic_side (h : ClosedOrbit f z T) (s t : ℝ) :
    0 < cut C.v (z s) * cut C.v (z t) := by
  have up (a b : ℝ) (ha : 0 ≤ C.L (z a)) : 0 < C.L (z b) := by
    obtain ⟨d,hd,he⟩ := h.periodic.exists_mem_Ioc h.pos b a
    rw [he]
    exact FourCycles.Excursion.upcross (f:=C.L ∘ z) hd.1
      (fun x _ => (C.rate h.toTrajectory x).differentiableAt)
      (fun x _ he => by rw [(C.rate h.toTrajectory x).deriv]; exact C.crosses (h.mem x) he) ha
  apply C.same
  by_cases ha : ∃ r, 0 ≤ C.L (z r)
  · obtain ⟨r,hr⟩ := ha
    exact mul_pos (up _ _ hr) (up _ _ hr)
  push Not at ha
  exact mul_pos_of_neg_of_neg (ha _) (ha _)

theorem perp (v : Plane) : ∃ u : Plane, u ≠ 0 ∧ along v u = 0 := by
  rcases eq_or_ne v 0 with rfl|h
  · exact ⟨(1,0),by simp,by simp [along]⟩
  refine ⟨(-v.2,v.1),?_,by unfold along; dsimp only; ring⟩
  intro he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact h (Prod.ext h₂ (neg_eq_zero.mp h₁))

theorem network_mark {m : Plane} (h : N.Pivot m) (hn : N.Interior) {p : Space} (hp : p ∈ N.support) :
    0 < V C.v m * V C.v (affine p) := by
  obtain ⟨u,hu,he⟩ := perp C.v
  obtain ⟨q,hq,t,_,he'⟩ := h.ray hu
  have he'' : cut C.v q = q.2 * V C.v m := by
    have hh := congrArg (along C.v) he'
    simp only [Sense.vector,along,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh
    unfold along at he
    unfold cut V along
    linear_combination hh + t*he
  have hs := C.network_side hq hp
  rw [he'',affine_cut (hn _ hp).ne',mul_mul_mul_comm] at hs
  exact pos_of_mul_pos_right hs (mul_nonneg (hn _ hq).le (hn _ hp).le)

theorem periodic_mark {m : Plane} (h : ClosedOrbit f z T)
    (hm : FourCycles.Surrounds (range (affine ∘ z)) m) (t : ℝ) :
    0 < V C.v m * V C.v (affine (z t)) := by
  obtain ⟨u,hu,he⟩ := perp C.v
  obtain ⟨B,hB⟩ := FourCycles.Frame.exists_frame u hu
  let D : FourCycles.Frame := ⟨-B.w,B.v,by
    have e := B.det
    simp only [wedge,Prod.fst_neg,Prod.snd_neg] at *
    linarith⟩
  obtain ⟨k,_,a,ha⟩ := D.surrounds_ray hm 1 (by norm_num)
  have hq : affine (z a) = m + k • u := by
    calc
      _ = D.point (D.x m) (D.y m+1*k) := ha
      _ = D.point (D.x m) (D.y m) + k • D.w := by ext <;> simp [FourCycles.Frame.point] <;> ring
      _ = _ := by rw [D.point_xy,show D.w = u from hB]
  have he' : V C.v (affine (z a)) = V C.v m := by
    rw [hq]
    simp only [V,along,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    unfold along at he
    linear_combination k*he
  have hs := C.periodic_side h a t
  rw [affine_cut (h.interior a).ne',affine_cut (h.interior t).ne',he',mul_mul_mul_comm] at hs
  exact pos_of_mul_pos_right hs (mul_nonneg (h.interior _).le (h.interior _).le)

theorem growing {m : Plane} {a t : ℝ} (h : Trajectory f z) (hw : 0 < (z t).2)
    (hs : 0 < V C.v m * V C.v (affine (z t)))
    (ha : 0 < a * wedge (affine (z t)-m) (vel f (affine (z t)))) :
    0 < deriv ((C.value a m ∘ affine) ∘ z) t := by
  apply C.rises (h.affine_rate hw.ne') hs
  convert mul_pos hw ha using 1
  simp only [comp_apply,wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

include C

theorem no_orbit (h : ClosedOrbit f z T) : False := by
  obtain ⟨m,hv,_,hm,_⟩ := h.encloses
  obtain ⟨x,hx,hn,⟨P,hP,ht⟩,he⟩ := h.projects
  let L : FourCycles.Loop (field f) := ⟨x,hx,hn,P,hP,ht⟩
  obtain ⟨B,hB⟩ := FourCycles.radial_frame (field f)
  let a := (field f).Y.dx m
  apply h.no_increase (C.value a m ∘ affine)
  apply strictMono_of_deriv_pos
  intro t
  apply C.growing h.toTrajectory (h.interior t) (C.periodic_mark h hm t)
  have h' : affine (z t) ∈ range L.z := he.symm ▸ mem_range_self t
  have hr := B.chords_angular hB L (he.symm ▸ hm) ((field_eval _ _).trans hv)
    (B.orbit_subset_chords L h') (fun eq => hm.1 (eq ▸ mem_range_self t))
  simpa only [FourCycles.Field.angular,field_eval] using hr

theorem no_interior (hi : ¬badInfinity f) (hs : SimpleZeros f) (hu : Network.WeakUnique f)
    (hn : N.Interior) : False := by
  obtain ⟨m,h⟩ := N.pivot_finite hi hs hu hn
  apply N.strict_no (C.value (Network.sense f m) m ∘ affine)
  · intro q hq
    have he := N.knot_mem hq
    exact (C.cont (C.network_mark h hn he)).comp (Ridge.affine_cont (hn _ he))
  intro a b y e
  apply strictMono_of_deriv_pos
  intro t
  have hw := hn _ (N.track_mem e t)
  exact C.growing e.orbit hw (C.network_mark h hn (N.track_mem e t)) (h.affine_angular e t hw)

end Certificate
end Chambers.Dulac
