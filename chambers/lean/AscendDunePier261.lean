import AscendDuneSwift261
import AscendDuneLeePoint261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Inlet
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Lee Flight)
variable {p : Params} {m : Plane} {G : Orbit} {s x y : ℝ} {z : ℝ → Space}
theorem heights (h : Bay p m) (u : Lee p)
    (hf : (Limit.fixed (model p)).Finite) (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (ht : ∀v∈Limit.omega (fun t=>z (-t)),0<v.2→affine v≠m)
    (hs : ∀ᶠ t in atTop, z (-t)∈u.inside) :
    ∃ v∈Limit.omega (fun t=>z (-t)), ∃ w∈Limit.omega (fun t=>z (-t)), 0<v.2 ∧ 0<w.2 ∧ (affine v).2<(affine w).2 := by
  obtain ⟨v,hv,hW⟩ := u.finite_point hf hz hs
  have hh := Wheel.omega_sub isClosed_closure (hs.mono (fun _ h => subset_closure h))
  have hy := (u.inside_limit (hh hv) hW).1
  have hne := ht _ hv hW
  obtain ⟨b,hb,hr,hb'⟩ := Limit.travels (Limit.reverse_solution hz.solution) hv
  let a:=fun t=>b (-t)
  have ha:Solution (model p) a:=by simpa [a,smul_smul] using Limit.reverse_solution hb
  have hr:a 0=v:=by simpa [a]
  have ha'(t):a t∈Limit.omega (fun t=>z (-t)):=hb' (-t)
  have he : compact (model p) (a 0)≠0 := by
    rw [hr]
    exact fun he => hne (h.unique _ hy ((evalu _ _).trans (finite_zero hW.ne' he).2))
  have hb := ha.trajectory he
  have hd := hb.height_pos (s:=0) (hr.symm ▸ hW)
  obtain ⟨t,ht⟩ : ∃ t, (affine (a t)).2≠(affine v).2 := by
    by_contra! he
    have hk (s : ℝ) (h' : s≠0) := extremal_force hb hd (hb.affine_moving (hd 0).ne') (hr.symm ▸ hy)
      h' (fun t => by rw [he,he])
    linarith only [hk 1 one_ne_zero,hk (-1) (by norm_num)]
  rcases lt_or_gt_of_ne ht with ht|ht
  · exact ⟨a t,ha' _,v,hv,hd _,hW,ht⟩
  exact ⟨v,hv,a t,ha' _,hW,hd _,ht⟩

theorem previous (h:Bay p m) (u:Lee p) (hf:(Limit.fixed (model p)).Finite)
    (hz:Trajectory (model p) z) (hw:0<(z 0).2)
    (ht : ∀v∈Limit.omega (fun t=>z (-t)),0<v.2→affine v≠m)
    (hs : ∀ᶠ t in atTop,z (-t)∈u.inside) :
    ∃ t, t<0 ∧ m.1<(affine (z t)).1 ∧ (affine (z t)).2=m.2 := by
  obtain ⟨v,hv,w,hw',hv₀,hw₀,hl⟩ := heights h u hf hz hw ht hs
  have hy:=hs.mono (fun _ h=>h.2.1)
  have hw:=hz.height_pos hw
  obtain ⟨b,hb,hb',hB⟩ := visits (s:= -1) hz hw hy (by norm_num) hw' hw₀ hv hv₀ (by simpa) 0
  obtain ⟨a,hab,ha',hA⟩ := visits hz hw hy one_ne_zero hv hv₀ hw' hw₀ (by simpa) b
  have ha := (h.sign_R ha').1.mp (by simpa using hA)
  have hh := (h.sign_R hb').2.mp (by simpa using hB)
  let y := fun t => m.2-(affine (z t)).2
  have hy (t : ℝ) : HasDerivAt y (-((z t).2*(vel (model p) (affine (z t))).2)) t := by
    have hv : HasDerivAt (fun t => (affine (z t)).2) ((z t).2*(vel (model p) (affine (z t))).2) t :=
      (hz.affine_rate (hw t).ne').snd
    exact hv.const_sub m.2
  by_contra! hn
  have hc := Excursion.upcross hab (fun t _ => (hy t).differentiableAt) (by
    intro t ht ht'
    have hneg := ht.2.trans_lt hb
    have heq := (sub_eq_zero.mp ht').symm
    have hx : (affine (z t)).1<m.1 := by
      apply lt_of_le_of_ne
      · exact le_of_not_gt (fun hh => hn t hneg hh heq)
      intro h₁
      have he:affine (z t)=m:=Prod.ext h₁ heq
      exact hz.affine_moving (hw t).ne' (he.symm ▸ (evalu ..).symm.trans h.zero)
    rw [(hy t).deriv,←evalu,←launch_at heq,h.launch_rate]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hw t) (mul_neg_of_neg_of_pos (sub_neg.mpr hx) h.upper)))
    (sub_nonneg.mpr ha.le)
  exact (sub_neg.mpr hh).not_ge hc.le

end Inlet
end Chambers.Ascend.Dune
