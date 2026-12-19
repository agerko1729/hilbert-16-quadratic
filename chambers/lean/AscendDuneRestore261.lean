import AscendDuneSafe261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Shore
variable (w : Shore) {v t y : ℝ} {z : Plane}

theorem opening (hp : Pure (w.site v t).emit) : ∀y,0<y→0<w.test v t y := by
  let u := w.site v t
  have he := w.center v t
  have h1 : 0<w.test v t 1 := by
    have hf := hp _ he
    rw [←w.head v t,w.det_row one_ne_zero,sub_self,zero_mul,add_zero,mul_one] at hf
    exact pos_of_mul_pos_right hf (sq_nonneg w.s)
  have hc : ContinuousOn (w.test v t) (Ioi 0) := by
    intro y hy
    have hh : 0<y := hy
    unfold test
    fun_prop (disch:=positivity)
  intro y hy
  by_contra! hn
  obtain ⟨z,hz,h₀⟩ := isPreconnected_Ioi.intermediate_value (show y∈Ioi 0 from hy)
    (show (1:ℝ)∈Ioi 0 by simp) hc ⟨hn,h1.le⟩
  have hr : vel (w.site v t).emit (w.row v t z)=0 := by rw [w.move (ne_of_gt hz),h₀];simp
  have hv := (w.canvas v t).dual.single (pure_dual hp)
    (m:=Site.turn (w.mark v)) (z:=Site.turn (w.row v t z))
    (by simpa [Site.turn,mark] using w.size)
    (by simpa [Site.turn,row] using mul_pos w.size hz) (dual_mark he) (dual_mark hr)
  have hz' : z=1 := by
    have hh := congrArg Prod.fst hv
    apply mul_left_cancel₀ w.size.ne'
    simpa [Site.turn,mark,row] using hh
  rw [hz'] at h₀
  exact h1.ne' h₀
end Shore
variable {u : Site}
theorem Ready.restore (h : Ready n u m) (ha : 0<u.a) (hb : u.b<0) :
    ∃ (w : Shore) (v t : ℝ),w.site v t=u ∧ w.mark v=m ∧ w.Safe v t := by
  let s := -m.2
  have hm := h.active
  have hs : 0<s := neg_pos.mpr hm.2
  let v := m.1/s
  let t := -u.b/s^2
  let c := (m.1-u.a/m.1)/s
  have ht : 0<t := div_pos (neg_pos.mpr hb) (sq_pos_of_pos hs)
  have hv : c<v := div_lt_div_of_pos_right (sub_lt_self _ (div_pos ha hm.1)) hs
  obtain ⟨he,hl⟩ := stationary hm h.low.1.zero
  have h1 : m.1≠0 := hm.1.ne'
  have h2 : m.2≠0 := hm.2.ne
  have hc : 1+t<c := by
    have hd : tr u.emit m=s*(c-1-t) := by rw [tr_emit,he,hl];unfold c t s;field_simp;ring
    have hh := pos_of_mul_pos_right (h.low.1.warm.trans_eq hd) hs.le
    linarith only [hh]
  let w : Shore := ⟨s,u.M,u.N,c,hs,h.hor,h.ver,(lt_add_of_pos_right 1 ht).trans hc⟩
  have hz : w.mark v=m := by
    ext <;> dsimp [Shore.mark,w,v,s] <;> field_simp
  have hg : w.site v t=u := by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · change (s*(u.M-2*v+c),s*(1-t-u.N*v))=(u.e,u.l)
      rw [he,hl];ext <;> dsimp [v,t,c,s] <;> field_simp <;> ring
    change (s^2*v*(v-c),-s^2*t)=(u.a,u.b)
    ext <;> dsimp [v,t,c,s] <;> field_simp <;> ring
  exact ⟨w,v,t,hg,hz,hv,ht.le,hc,w.opening (by rw [hg];exact h.pure),fun hn=>(ht.ne' hn).elim⟩
end Chambers.Ascend.Dune
