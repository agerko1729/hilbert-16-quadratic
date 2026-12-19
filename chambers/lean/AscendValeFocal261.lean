import AscendValeLeg261
import AscendValeFactor261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

theorem one_pivot (h : Mark p) (hs : Septic p) (ha : Pin p (vertex p) a) (B : Half H) :
    Pivot (fderiv ℝ (scoreJet B a) (code p)) 1 := by
  let w : Base := (0,0,1)
  let g := curveJet p w
  let v := fun t => small (form (g t))
  have hv : ContinuousAt v 0 := (factors h).1.comp_of_eq (smooth_jet h hs w).continuousAt (start_jet h hs w)
  have hn : 0<v 0 := by simpa only [v,g,start_jet h hs w,form_code] using (terms h hs).1
  apply leg (target_diff h ha B) (target_zero h hs ha B) (smooth_jet h hs w).differentiableAt
    (start_jet h hs w) hv hn.ne'
  filter_upwards [jets h hs w le_rfl zero_le_one,
    ((route h hs w).eventually (moment h ha B)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hm ht'
  let u:=form (g t)
  have hu : Mark u := ht.1
  have he : Shelf.grade u=t := ht.2.1.trans (mul_one _)
  let Q:=mode (field (model u)) (vertex u)
  have hh : D4 Q≠0 := right_ne_zero_of_mul ((grade_pos hu).mp (he.symm ▸ ht')).ne'
  have hi (i : Fin 3) (hv : 2*i.val≤2) := hm hu i _ _ _ (F4 Q) hh hv
  refine ⟨?_,fun j hj => ?_⟩
  · rw [hi 1 (by decide)]
    change (0:ℝ)^0*(Hopf.pref (anchor u) 2*D4 Q)=t*small u
    rw [pow_zero,one_mul,small_scale hu,he]
  rw [hi j (by omega),zero_pow (by omega),zero_mul]

theorem two_pivot (h : Mark p) (hs : Septic p) (ha : Pin p (vertex p) a) (B : Half H) :
    Pivot (fderiv ℝ (scoreJet B a) (code p)) 2 := by
  let w : Base := (0,1,0)
  let g := curveJet p w
  let v := fun t => -(1+2*p.q)*large (form (g t))
  have hv : ContinuousAt v 0 := continuousAt_const.mul
    ((factors h).2.comp_of_eq (smooth_jet h hs w).continuousAt (start_jet h hs w))
  have hn : v 0<0 := by
    simpa only [v,g,start_jet h hs w,form_code] using mul_neg_of_neg_of_pos (neg_neg_of_pos h.bank) (terms h hs).2
  apply leg (target_diff h ha B) (target_zero h hs ha B) (smooth_jet h hs w).differentiableAt
    (start_jet h hs w) hv hn.ne
  filter_upwards [jets h hs w zero_le_one le_rfl,
    ((route h hs w).eventually (moment h ha B)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hm ht'
  let u:=form (g t)
  have hu : Mark u := ht.1
  have he : Shelf.grade u=0 := ht.2.1.trans (mul_zero _)
  have hf := (grade_eq_zero hu).mp he
  have hl : Focused.strength u=5+(1+2*p.q)*t := by simpa only [w,mul_one] using ht.2.2
  let Q:=mode (field (model u)) (vertex u)
  have hd : D4 Q=0 := by simpa [Q,Hopf.first] using hf
  have hj := hu.second hf (hl.symm ▸ lt_add_of_pos_right 5 (mul_pos h.bank ht'))
  have hi (i : Fin 3) (hv : 2*i.val≤4) := hm hu i _ _ _ (F6 Q hd) hj.ne hv
  refine ⟨?_,fun j hj => ?_⟩
  · rw [hi 2 (by decide)]
    change (0:ℝ)^0*(Hopf.pref (anchor u) 4*Hopf.second (model u) (vertex u))=t*(-(1+2*p.q)*large u)
    rw [pow_zero,one_mul,large_scale hu hf,hl];ring
  rw [hi j (by omega),zero_pow (by omega),zero_mul]

theorem septic_diag (h : Mark p) (ha : Pin p (vertex p) a) (B : Half H) :
    ∀ᶠ z in 𝓝 (code p),Mark (form z) → Septic (form z) → scoreJet B a z=0 := by
  filter_upwards [moment h ha B] with z hz hv hs
  obtain ⟨he,hh⟩ := hv.third hs.1 hs.2
  have hm : D4 (mode (field (model (form z))) (vertex (form z)))=0 := by simpa [Hopf.first] using hs.1
  funext i
  rw [hz hv i _ _ _ (F8 _ hm he) hh.ne' (by omega),zero_pow (by omega),zero_mul]
  rfl

end Chambers.Ascend.Basin.Vale
