import AscendEachProject261
import AscendRoofBound261

/-! Strict fence pressure, including a return from the
    warm side of the trace sheet. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Pull
open FourCycles (Params)
open Ascend (LargerSide)
variable {p : Params} (u : Flight p.flipped)
include u in
theorem fence_after (hp : LargerSide p) (hq' : 1/2≤p.q) :
    ∃ M, 0<M ∧ ∀ c, 0≤c → ∀ t : Params, LargerSide t → t.q=p.q → t.C=p.C →
      t.A=p.flipped.A+c*(W₀ p).1 → p.flipped.e+c*(W₀ p).2.1≤t.e →
      p.flipped.j+c*(W₀ p).2.2+c^2*M<t.j → Nonempty (Fence t) := by
  let f := fun y => shape p (u.tangent y) y
  let g := fun y => tilt p (u.tangent y) (u.ratioTerm y) y
  obtain ⟨B,_,hB⟩ := all_bound u
  obtain ⟨M,hM,hr⟩ := remainder p.flipped (W₀ p) B
  refine ⟨M,hM,?_⟩
  intro c hc t ht hq hC hA he hj
  obtain ⟨h₁,h₂⟩ := edit (g:=f) c u.tangent_bound u.end_high (fun y hy => (hB y hy).1)
  obtain ⟨h₃,h₄⟩ := edit (g:=g) c u.ratio_bound u.ratioTerm_high (fun y hy => (hB y hy).2)
  refine ⟨⟨ht,p.flipped,hq,hC,u,edited u.tangent f c,edited u.ratioTerm g c,?_,h₁,h₃,h₂,h₄,?_⟩⟩
  · intro y hy
    apply ((u.tangent_rate hy).fun_add ((move_D u hp hy).const_mul c)).congr_deriv
    unfold edited g;ring
  intro y hy
  apply sub_pos.mp
  let m := u.tangent y
  let n := u.ratioTerm y
  apply lt_of_le_of_lt _ (outruns (r:=shift p.flipped (W₀ p) c) hq hC hA he hj hy)
  change 0≤res (shift p.flipped (W₀ p) c) (m+c*f y) y-
    (n+c*g y)*Flight.run (shift p.flipped (W₀ p) c) (m+c*f y) y+c^2*M
  rw [expand]
  have hQ := (u.run_pos hy).ne'
  have he' : n*Flight.run p.flipped m y=res p.flipped m y := div_mul_cancel₀ _ hQ
  have hg : g y*Flight.run p.flipped m y=RV p.flipped (V p) m y-square p y+
      f y*(Rm p.flipped m y-n*y^2)-n*QV p.flipped (V p) y := div_mul_cancel₀ _ hQ
  have hv : RV p.flipped (W₀ p) m y=RV p.flipped (V p) m y+cost p*y := by
    simp only [W₀,RV];ring
  rw [he',hg,hv,show QV p.flipped (W₀ p) y=QV p.flipped (V p) y from rfl]
  have hh := hr (f y) (g y) y hy (hB y hy).1 (hB y hy).2
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg c),mul_nonneg hc (bonus hq' hy)]

end Chambers.Bautin.Sky.Pull

namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin.Sky (Flight)
open Bautin.Sky.Pull (V W₀)
open Shelf (advance room)
variable {r : Params} {f : ℝ → Base} {d : Base}

theorem hold (h : LargerSide r) (hZ : 0≤r.R r.A) (hq : 1/2≤r.q) (hh : 0<room r r.A)
    (u : Flight r.flipped) (hd : HasDerivAt f d 0) (h₀ : f 0=base r) (hs : Gain r d)
    (hprev : ∀ᶠ t in 𝓝[<] (0:ℝ),r.A≤(f t).1) :
    ∀ᶠt in 𝓝[<] 0,LargerSide (fit r (f t)) → Nonempty (Bautin.Sky.Fence (fit r (f t)).flipped) := by
  have hv : FourCycles.Variation.κ r≤0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hZ) h.pos.le
  have he : (W₀ r).2.1=r.e*r.direction.A-r.A*r.direction.e := by
    unfold W₀ V Bautin.Sky.Pull.cost;rw [max_eq_left (neg_nonneg.mpr hv)];ring
  have hs : r.direction.A*(turned r d).2.1<d.1*(W₀ r).2.1 ∧
      r.direction.A*(turned r d).2.2<d.1*(W₀ r).2.2 := by
    unfold Gain Bautin.Sky.Press.V at hs
    rw [he]
    simp only [turned,W₀,V]
    constructor
    · linarith only [mul_lt_mul_of_pos_right hs.1 h.pos]
    simp only [div_eq_mul_inv] at hs ⊢
    linarith only [hs.2]
  let F := fun t => base (fit r (f t)).flipped
  have hF : F 0=base r.flipped := by simp [F,h₀]
  let a := r.direction.A
  let k := 1/r.A^2
  let D := turned r d
  let c := fun t => -((F t).1-(F 0).1)/a
  have ha : 0<a := Shelf.advance h hh
  have hA : 0<r.A := h.pos
  have hb : 0<k := by unfold k;positivity
  have hfd : HasDerivAt F (k • D) 0 := by
    have hw := flip_rate (p:=r) (by rw [h₀];exact hA) hd
    rw [h₀,original] at hw
    exact hw
  have hc : HasDerivAt c (k*d.1/a) 0 := by
    have hi : HasDerivAt (fun t => (F t).1) (k*(-d.1)) 0 := hfd.fst
    simpa [c] using ((hi.sub_const (F 0).1).fun_neg.div_const a)
  have h₀ : c 0=0 := by simp [c]
  obtain ⟨M,_,hM⟩ := Bautin.Sky.Pull.fence_after u h hq
  have step (K y z : ℝ) (g : ℝ → ℝ) (hg : HasDerivAt g (k*y) 0) (he : a*y<d.1*z) :
      ∀ᶠ t in 𝓝[<] 0, g 0+c t*z+(c t)^2*K<g t := by
    have hr : k*y-k*d.1/a*z<0 := by
      have he' : y<d.1*z/a := (lt_div_iff₀ ha).mpr (by linarith only [he])
      rw [show k*d.1/a*z=k*(d.1*z/a) by ring]
      exact sub_neg.mpr (mul_lt_mul_of_pos_left he' hb)
    have hv := (hg.sub_const (g 0)).fun_sub ((hc.mul_const z).fun_add ((hc.fun_pow 2).mul_const K))
    simp only [h₀,zero_pow (by norm_num : (1:ℕ)≠0),Nat.reduceSub,mul_zero,zero_mul,add_zero] at hv
    have hs := before_pos hv hr (by simp [h₀])
    filter_upwards [hs] with t ht
    linarith only [ht]
  have he := step 0 D.2.1 (W₀ r).2.1 _ hfd.snd.fst hs.1
  have hj := step M D.2.2 (W₀ r).2.2 _ hfd.snd.snd hs.2
  filter_upwards [he,hj,hprev] with t he hj hprev hq
  have hi : 0≤c t := by
    unfold c;rw [hF]
    exact div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr (one_div_le_one_div_of_le h.pos hprev))) ha.le
  rw [hF,mul_zero,add_zero] at he
  rw [hF] at hj
  apply hM (c t) hi _ hq.mirror rfl rfl _ he.le hj
  change (F t).1=(base r.flipped).1+c t*(-a)
  unfold c
  rw [hF]
  field_simp;ring

end Chambers.Ascend.Duets.OneEach