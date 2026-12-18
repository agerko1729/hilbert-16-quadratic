import Spectrum261

/-! Exact certificates for direction signs. A full cycle of
three distinct directions is recorded up to cyclic shift. -/
open Set
noncomputable section
namespace Chambers.Signs
open Chambers.Affine
variable {ι : Type} {x : Spot} {u v w : Plane} {a b c : Color}

abbrev np : Color := (true,true)
abbrev nm : Color := (true,false)
abbrev sp : Color := (false,true)
abbrev sm : Color := (false,false)

def shade (x : Spot) (v : Plane) (a : Color) :=
  root x.1 v ∧ weight x.1 x.2 v ≠ 0 ∧ tint x v = a

def full (x : Spot) (d : Code) : Prop := clean x ∧ code x = d

theorem pack [Finite ι] {V : ι → Plane} {T : ι → Color} (hi : ¬badInfinity x.1)
    (ht : ∀ i, shade x (V i) (T i)) (he : ∀ i j, i ≠ j → wedge (V i) (V j) ≠ 0)
    (hc : (dirs x.1).encard = ENat.card ι) :
    full x (render T (fun i j k => spins (V i) (V j) (V k) < 0)) := by
  have hg : lists x.1 V := ⟨fun i => (ht i).1,he⟩
  refine ⟨⟨hi,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,t,hn,rfl⟩ := covers hg hc hz
    rw [scale_weight]
    exact mul_ne_zero (pow_ne_zero _ hn) (ht i).2.1
  rw [code_list hg hc,funext (fun i => (ht i).2.2)]

def single (a : Color) : Code := ({a},∅)
def triple (a b c : Color) : Code := ({a,b,c},{(a,b,c),(b,c,a),(c,a,b)})

theorem solo (hi : ¬badInfinity x.1) (hk : angularTag x.1 = 1) (ha : shade x u a) :
    full x (single a) := by
  have hh : (dirs x.1).encard = ENat.card (Fin 1) := by
    rw [count_dirs ((infinity_regular_iff _).mp hi).2,hk]
    simp
  have hx := pack (V:=fun _ : Fin 1 => u) (T:=fun _ => a) hi (fun _ => ha)
    (fun i j hn => (hn (Subsingleton.elim _ _)).elim) hh
  simpa [spins,spin_same,render,single] using hx

theorem wedge_rev (u v : Plane) : wedge u v = -wedge v u := by unfold wedge; ring
theorem rotate (u v w : Plane) : spins v w u = spins u v w := by unfold spins; ring
theorem flip (u v w : Plane) : spins w v u = -spins u v w := by unfold spins wedge; ring

theorem spin1 (u v : Plane) : spins u u v = 0 := by simp [spins,spin_same]
theorem spin2 (u v : Plane) : spins u v v = 0 := by simp [spins,spin_same]
theorem spin3 (u v : Plane) : spins u v u = 0 := by simp [spins,spin_same]

theorem trio (hi : ¬badInfinity x.1) (hk : angularTag x.1 = 3)
    (ha : shade x u a) (hb : shade x v b) (hc : shade x w c)
    (hz : spins u v w < 0) : full x (triple a b c) := by
  have hh : (dirs x.1).encard = ENat.card (Fin 3) := by
    rw [count_dirs ((infinity_regular_iff _).mp hi).2,hk]
    simp
  let V := ![u,v,w]
  let T := ![a,b,c]
  have ht : ∀ i, shade x (V i) (T i) := by
    intro i; fin_cases i <;> assumption
  have he : ∀ i j, i ≠ j → wedge (V i) (V j) ≠ 0 := by
    have hh' := hz.ne
    simp only [spins,mul_ne_zero_iff] at hh'
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [V,hh'.1.1,hh'.1.2,hh'.2,wedge_rev v u,wedge_rev w v,wedge_rev u w]
  have hx := pack hi ht he hh
  have hy : render T (fun i j k => spins (V i) (V j) (V k) < 0) = triple a b c := by
    apply Prod.ext
    · apply Set.ext
      intro z
      simp [render,T,triple,Fin.exists_fin_succ,eq_comm]
      tauto
    apply Set.ext
    intro z
    simp [render,V,T,triple,Fin.exists_fin_succ,spin1,spin2,spin3,
      rotate u v w,rotate v w u,flip u v w,flip v w u,flip w u v,hz,hz.not_gt,eq_comm]
  rwa [hy] at hx

open Classical in
def flags (d : Code) : Bool × Bool × Bool × Bool :=
  (decide (nm ∈ d.1),decide (sp ∈ d.1),decide ((np,sm,sp) ∈ d.2),decide ((np,np,nm) ∈ d.2))

end Chambers.Signs
