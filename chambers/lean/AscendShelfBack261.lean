import AscendShelfBan261

/-! Strict opposite comparison along both signs
of the trace translation with a small outward tilt. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open Bautin.Sky (Flight)
open Bautin.Sky.Pull (V)
variable {x : U} {v : Site} {i b : ℝ}

def liftRate (p : Params) (i b : ℝ) :=
  -(i/p.direction.A)*(grade p/(1+p.A))+b*scale p p.A*p.A

theorem Approach.signs (h : Approach x v) (hb : 0<b) (hj : 0<liftRate h.chart i b) :
    let p := h.chart
    let d := velocity p (i/p.direction.A) b
    d.1*(V p).2.1<p.direction.A*(turned p d).2.1 ∧
    d.1*(V p).2.2<p.direction.A*(turned p d).2.2 := by
  let p := h.chart
  have hv : FourCycles.Variation.κ p=0 := by
    have ht : p.R p.A=0 := (height_eq h.range.hp).trans h.height
    simp [FourCycles.Variation.κ,ht]
  have ha : 0<p.direction.A := advance h.range h.room_pos
  have hg : 0<b*scale p p.A*p.A := mul_pos (mul_pos hb (scale_pos p _)) h.range.pos
  unfold p at hv ha hg
  unfold liftRate at hj
  dsimp only
  generalize he : i/h.chart.direction.A=s at hj ⊢
  simp only [velocity,V,turned,hv,rate,Bautin.Sky.Press.V,zero_mul,add_zero]
  constructor
  · linarith only [mul_pos ha hg]
  have h := mul_pos ha hj
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem Approach.behind (h : Approach x v) (hn : (field x).cycles.encard=3) (hb : 0<b)
    (hj : 0<liftRate h.chart i b) (u : Flight h.chart.flipped) :
    ∀ᶠ t in 𝓝[<] 0, ¬GoodPair x (glide i b v t) ∧ ¬Nonempty (Flight (form (glide i b v t)).flipped) := by
  let r := h.chart
  let f := fun t => base (form (glide i b v t))
  let F := fun t => base (fit r (f t)).flipped
  let d := velocity r (i/r.direction.A) b
  have hs := h.signs hb hj
  have hd : HasDerivAt f d 0 := h.rates' i b
  have h₀ : f 0=base r := by simp [f,r,chart]
  have hF : F 0=base r.flipped := by simp [F,h₀]
  let a := r.direction.A
  let k := 1/r.A^2
  let D := turned r d
  let c := fun t => -((F t).1-(F 0).1)/a
  have ha : 0<a := advance h.range h.room_pos
  have hA : 0<r.A := h.range.pos
  have hb : 0<k := by unfold k;positivity
  have hfd : HasDerivAt F (k • D) 0 := by
    have hw := flip_rate (p:=r) (by rw [h₀];exact hA) hd
    rw [h₀,original] at hw
    exact hw
  have hc : HasDerivAt c (k*d.1/a) 0 := by
    have hi : HasDerivAt (fun t => (F t).1) (k*(-d.1)) 0 := hfd.fst
    simpa [c] using ((hi.sub_const (F 0).1).fun_neg.div_const a)
  have h₀ : c 0=0 := by simp [c]
  obtain ⟨M,_,hM⟩ := Bautin.Sky.Pull.roof_flat u h.range ((height_eq h.range.hp).trans h.height)
  have step (K y z : ℝ) (g : ℝ → ℝ) (hg : HasDerivAt g (k*y) 0) (he : d.1*z<a*y) :
      ∀ᶠ t in 𝓝[<] 0, g t+(c t)^2*K<g 0+c t*z := by
    have hr : k*d.1/a*z-k*y<0 := by
      have he' : d.1*z/a<y := (div_lt_iff₀ ha).mpr (by linarith only [he])
      rw [show k*d.1/a*z=k*(d.1*z/a) by ring]
      exact sub_neg.mpr (mul_lt_mul_of_pos_left he' hb)
    have hv := (hc.mul_const z).fun_sub ((hg.sub_const (g 0)).fun_add ((hc.fun_pow 2).mul_const K))
    simp only [h₀,zero_pow (by norm_num : (1:ℕ)≠0),Nat.reduceSub,mul_zero,zero_mul,add_zero] at hv
    have hs := before_pos hv hr (by simp [h₀])
    filter_upwards [hs] with t ht
    linarith only [ht]
  have he := step 0 D.2.1 (V r).2.1 _ hfd.snd.fst hs.1
  have hj := step M D.2.2 (V r).2.2 _ hfd.snd.snd hs.2
  have hr := (h.glide_near i b).eventually (valid h.range h.focused.amplitude)
  filter_upwards [hr.filter_mono nhdsWithin_le_nhds,he,hj] with t ht he hj
  let w := glide i b v t
  rw [hF,mul_zero,add_zero] at he
  rw [hF] at hj
  have hv : Continuous (fun z => (form (move w z)).flipped.j+c t^2*M) := by
    simp only [Params.flipped,form,move];fun_prop
  apply ban_back hn ht.1
  filter_upwards [hv.continuousAt.eventually_mem (Iio_mem_nhds
    (show (form (move w w.2.2.2)).flipped.j+c t^2*M<_ from hj))] with z hz hq
  apply hM (c t) _ hq.mirror rfl rfl _ he.le hz
  change (F t).1=(base r.flipped).1+c t*(-a)
  unfold c
  rw [hF]
  field_simp;ring

end Chambers.Ascend.Shelf