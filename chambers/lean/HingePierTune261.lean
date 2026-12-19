import HingePierMark261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}
open Ascend (Base fit LeastSide)
variable {x y r:ℝ}
open Offset (Raw)
variable {a w:Raw}

def tune (a:Raw) (m:Plane) (t:ℝ):Raw:=⟨a.q,a.B,a.C,a.d+t,a.e,a.j-t*m.1,a.g⟩
theorem tune_zero (a:Raw) (m:Plane) (t:ℝ):vel (tune a m t).make m=vel a.make m:=by
  ext <;>simp [vel,hom,Raw.make,tune] <;>ring
theorem tune_tr (a:Raw) (m:Plane) (t:ℝ):tr (tune a m t).make m=tr a.make m+t:=by simp [tr,tune,Raw.make];ring
@[simp] theorem init (a:Raw) (m:Plane):tune a m 0=a:=by simp [tune]
theorem seeks (hp:Post a.make m z) (hc:Credit a.make m 3 1):
    ∃t,tr (tune a m t).make m<0 ∧ 3≤(sizes (tune a m t).make m).2:=by
  have ha:Continuous (fun t:ℝ=>(tune a m t).make):=by
    apply continuous_pi;intro i;fin_cases i <;>simp [tune,Raw.make] <;>fun_prop
  have hb:Tendsto (fun t:ℝ=>((tune a m t).make,m)) (𝓝[<] 0) (𝓝 (a.make,m)):=by
    have hh:Tendsto (fun t:ℝ=>(tune a m t).make) (𝓝 0) (𝓝 a.make):=by simpa only [init] using ha.tendsto 0
    exact (hh.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  obtain ⟨t,ht,hh⟩:=((hb.eventually hc).and (show ∀ᶠt in 𝓝[<] (0:ℝ),t<0 from self_mem_nhdsWithin)).exists
  have hj:tr (tune a m t).make m<0:=by rw [tune_tr,hp.flat,zero_add];exact hh
  exact ⟨t,hj,ht ((tune_zero a m t).trans hp.room.zero) (by rwa [mul_one])⟩
theorem proper (h:Order a) (hp:Post a.make m z) (hc:Credit a.make m 3 1):Proper a:=by
  obtain ⟨t,ht,ha⟩:=seeks hp hc
  have hv:Order (tune a m t):=h
  have hy:=hv.proper ht.ne (mark ((show (2:ℕ∞)≤3 by norm_num).trans ha))
  exact ⟨hy.left,hy.right,hy.least⟩
def edits (a:Raw) (m:Plane) (t:ℝ):Raw:=
  let b:=Corners.push a m t
  let x:=Corners.shift m t
  tune b x (-tr b.make x)
theorem edited (a:Raw) (m:Plane) (t:ℝ):
    vel (edits a m t).make (Corners.shift m t)=0 ∧ tr (edits a m t).make (Corners.shift m t)=0:=by
  unfold edits;rw [tune_zero,tune_tr,add_neg_cancel];exact ⟨Corners.pushed ..,rfl⟩
theorem edits_near (hp:Post a.make m z):
    Tendsto (fun t:ℝ=>((edits a m t).make,Corners.shift m t)) (𝓝[>] 0) (𝓝 (a.make,m)):=by
  have hi:edits a m 0=a:=by simp [edits,Corners.restore hp.room.zero,Corners.shift,hp.flat]
  have hc:Continuous (fun t:ℝ=>((edits a m t).make,Corners.shift m t)):=by
    apply Continuous.prodMk
    · apply continuous_pi;intro i;fin_cases i <;>simp [edits,tune,Corners.push,Corners.shift,Raw.make,tr] <;>fun_prop
    unfold Corners.shift;fun_prop
  simpa [hi,Corners.shift] using ((hc.tendsto 0).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))

end Pier

end Chambers.Hinge
