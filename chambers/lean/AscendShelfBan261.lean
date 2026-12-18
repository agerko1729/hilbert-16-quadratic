import AscendShelfSides261
import AscendShelfCurve261

/-! A strict comparison up to a small vertical
detuning rules out both a connection and every
accessible ordinary weak pair. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open Bautin.Sky (Flight Fence Roof)
variable {x : U} {v : Site} {i b : ℝ}

theorem ban_front (h : LargerSide (form v))
    (hf : ∀ᶠ t in 𝓝 v.2.2.2, LargerSide (form (move v t)) → Nonempty (Fence (form (move v t)))) :
    ¬GoodPair x v ∧ ¬Nonempty (Flight (form v)) := by
  have hx := hf.self_of_nhds h
  refine ⟨?_,Bautin.Sky.Press.no_fence hx.some⟩
  intro hp
  have hz := grounded hp.2.focus
  rw [hz] at hf
  obtain ⟨t,ht,hh,hf⟩ := (eventually_mem_nhdsWithin.and
    (((rising hz).eventually hp.above).and (hf.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨⟨hq,hb,_,m,⟨s⟩⟩,_⟩ := hh ht
  exact s.no_front_fence hq hb.le (hf hq)

theorem ban_back (hn : (field x).cycles.encard=3) (h : LargerSide (form v))
    (hf : ∀ᶠ t in 𝓝 v.2.2.2, LargerSide (form (move v t)) → Nonempty (Roof (form (move v t)).flipped)) :
    ¬GoodPair x v ∧ ¬Nonempty (Flight (form v).flipped) := by
  have hx := hf.self_of_nhds h
  refine ⟨?_,Bautin.Sky.Press.no_roof hx.some⟩
  intro hp
  have hz := grounded hp.2.focus
  rw [hz] at hf
  obtain ⟨t,ht,hh,hf⟩ := (eventually_mem_nhdsWithin.and
    (((rising hz).eventually hp.above).and (hf.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨⟨hq,hb,_,m,⟨s⟩⟩,hj⟩ := hh ht
  exact s.no_back_roof hq hb.le ((reflected_total hj).trans hn) (hf hq)

theorem Approach.glide_near (h : Approach x v) (i b : ℝ) :
    Tendsto (glide i b v) (𝓝 0) (𝓝 v) := by
  have hs := (regular h.range h.room_pos i b).continuousAt.tendsto
  simp only [same] at hs
  exact hs.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)

theorem Approach.rates' (h : Approach x v) (i b : ℝ) :
    HasDerivAt (fun t => base (form (glide i b v t))) (velocity h.chart (i/h.chart.direction.A) b) 0 := by
  have hh := rates h.range h.focused h.room_pos (i/h.chart.direction.A) b
  rw [div_mul_cancel₀ _ (advance h.range h.room_pos).ne'] at hh
  exact hh

theorem Approach.earlier (h : Approach x v) (hi : i<0) (hg : grade h.chart<0)
    (u : Flight h.chart) :
    ∀ᶠ t in 𝓝[<] 0, ¬GoodPair x (glide i 0 v t) ∧ ¬Nonempty (Flight (form (glide i 0 v t))) := by
  open Bautin.Sky.Press in
  let p := h.chart
  let a := p.direction.A
  let s := i/a
  let F := fun t => base (form (glide i 0 v t))
  let b := -(grade p/(1+p.A))/2
  have ha : 0<a := advance h.range h.room_pos
  have hs : s<0 := div_neg_of_neg_of_pos hi ha
  have hb : 0<b := div_pos (neg_pos.mpr (div_neg_of_neg_of_pos hg (add_pos zero_lt_one h.range.pos))) (by norm_num)
  have h₀ : F 0=base p := by simp [F,p,chart]
  have hfd : HasDerivAt F (velocity p s 0) 0 := h.rates' i 0
  obtain ⟨d,M,hd,_,hu⟩ := fence u h.range ((height_eq h.range.hp).trans h.height) hb
  have step (K y z : ℝ) (g : ℝ → ℝ) (hg : HasDerivAt g (s*y) 0) (he : z<y) :
      ∀ᶠ t in 𝓝[<] 0, g 0+s*t*z+(s*t)^2*K<g t := by
    have hc := (hasDerivAt_id' (0:ℝ)).const_mul s
    have hv := (hg.sub_const (g 0)).fun_sub ((hc.mul_const z).fun_add ((hc.fun_pow 2).mul_const K))
    simp only [mul_zero,mul_one,zero_pow (by norm_num : (1:ℕ)≠0),Nat.reduceSub,zero_mul,add_zero] at hv
    have ht := before_pos hv (sub_neg.mpr (mul_lt_mul_of_neg_left he hs)) (by simp)
    exact ht.mono fun _ h => by linarith only [h]
  simp only [velocity,zero_mul,sub_zero,add_zero] at hfd
  have he := step 0 p.direction.e ((V p).2.1-d) (fun t => (F t).2.1)
    hfd.snd.fst (sub_lt_self _ hd)
  have hj := step M (rate p) ((V p).2.2+b) (fun t => (F t).2.2)
    hfd.snd.snd (by unfold rate b at *;linarith only [hb])
  rw [h₀] at he hj
  have hr := (h.glide_near i 0).eventually (valid h.range h.focused.amplitude)
  filter_upwards [hr.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin,he,hj] with t ht hs' he hj
  let w := glide i 0 v t
  have hc : Continuous (fun z => (form (move w z)).j) := by simp only [form,move];fun_prop
  apply ban_front ht.1
  filter_upwards [hc.continuousAt.eventually_mem (Ioi_mem_nhds (show _<(form (move w w.2.2.2)).j from hj))] with z hz hq
  apply hu _ (mul_pos_of_neg_of_neg hs hs') _ hq rfl rfl _ _ hz
  · change p.A+i*t=p.A+s*t*a
    unfold s;field_simp
  rw [mul_zero,add_zero] at he
  exact he.le

end Chambers.Ascend.Shelf