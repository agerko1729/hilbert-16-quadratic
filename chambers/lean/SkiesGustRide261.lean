import SkiesGustBend261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Tide
open Chambers.Affine Trine Wheel
variable {p C s h z u:ℝ} {x y:Box}
variable {e:Bool} {d:ℝ} {w:Data} {f:Coeff}
open Gust
theorem Twin.carries (v:Twin p x y) (hc:0<C) (hu:1<p*b x) (hm:Move e p x y s h)
    (hg:Wake (F p C x s)) (hs:0<dir e*h) (he:0<dir e*shift p y h):Possible (dir e) (data p C y):=by
  have hh:=v.now.ready hc h
  apply (poss (dir e) _ _).mp (qualifies hh ((eq_south hc).mpr (v.floor ▸ hu)) ?_ (v.bends hc hm hg hs))
  change Off _ (F p C y h)
  constructor
  · rw [F,rt,mul_left_comm];exact mul_pos (sq_pos_of_pos hc) hs
  rw [shear hc v.now,mul_left_comm];exact mul_pos (sq_pos_of_pos hc) he
def aim (p:ℝ) (x:Box):=home p (a x) (b x)
theorem reach (hx:Base p x) (hu:1<p*b x):b x+2<c (aim p x):=by
  have hp:1/k p<a x:=(div_lt_iff₀ hx.kp).mpr (by
    unfold k
    linarith only [hu,hx.ap,mul_lt_mul_of_pos_left hx.outer hx.power])
  change b x+2<a x+b x+2-1/k p
  linarith only [hp]
theorem replace (hc:0<C) (hx:Base p x) (hu:1<p*b x)
    (he:dir e*(t p x-1)≤0) (hs:0<dir e*shift p x s) (hg:Wake (F p C x s)):
    Holds (dir e) (data p C x) f↔Holds (dir e) (data p C (aim p x)) f:=by
  let y:=aim p x
  let X:=fun u:ℝ=>(a x,b x,u)
  let Z:=fun u=>data p C (X u)
  have hy:Base p y:=home_good hx.power hx.gap hx.outer
  have h₀:t p y=1:=home_time hx.power
  have hh (u:ℝ):Data.Smooth Z u:=by constructor <;>unfold Z data cut X a b c <;>fun_prop
  let D:=shift p x s
  cases e
  · have he:1≤t p x:=by simpa [dir] using he
    have hs:D<0:=by simpa [dir] using hs
    have ht:=time_grow hy hx rfl rfl (h₀.trans_le he)
    apply (hold_path (F:=Z) ht (fun u _=>hh u) ?_).symm
    intro u hu'
    have v:Twin p x (X u):=⟨hx,⟨hx.power,hx.gap,hx.outer,hy.side.trans_le hu'.1⟩,rfl,rfl⟩
    let E:=D*(u-1)/(c x-1)
    have hE:E<0:=div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hs (sub_pos.mpr v.now.side)) (sub_pos.mpr hx.side)
    let n:=E-r p*(t p (X u)-1)
    have hw:shift p (X u) n=E:=by unfold shift n;ring
    have hz:1≤t p (X u):=h₀.symm.trans_le (climb hy v.now rfl rfl hu'.1 hu).1
    have hn:n<0:=(sub_le_self _ (mul_nonneg hx.rp.le (sub_nonneg.mpr hz))).trans_lt hE
    refine v.carries (e:=false) (h:=n) hc hu ⟨hu'.2,(reach hx hu).le.trans hu'.1,hs.le,?_⟩ hg
      (by simpa [dir] using hn) (by rw [hw];simpa [dir] using hE)
    rw [hw];exact (div_mul_cancel₀ _ (sub_pos.mpr hx.side).ne').ge
  have he:t p x≤1:=by simpa [dir] using he
  have hs:0<D:=by simpa [dir] using hs
  have ht:=time_grow hx hy rfl rfl (he.trans_eq h₀.symm)
  apply hold_path (F:=Z) ht (fun u _=>hh u)
  intro u hu'
  have v:Twin p x (X u):=⟨hx,⟨hx.power,hx.gap,hx.outer,hx.side.trans_le hu'.1⟩,rfl,rfl⟩
  let n:=D-r p*(t p (X u)-1)
  have hw:shift p (X u) n=D:=by unfold shift n;ring
  have hz:t p (X u)≤1:=(climb v.now hy rfl rfl hu'.2 hu).1.trans_eq h₀
  have hn:0<n:=sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hx.rp.le (sub_nonpos.mpr hz)).trans_lt hs)
  exact v.carries (e:=true) (h:=n) hc hu ⟨hu'.1,hs.le,hw.le⟩ hg
      (by simpa [dir] using hn) (by rw [hw];simpa [dir] using hs)
end Chambers.Skies.Median.Coast.Wave.Tide