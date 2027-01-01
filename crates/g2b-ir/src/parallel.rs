use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

pub struct ParallelRunner;

impl ParallelRunner {
    pub fn worker_count(item_count: usize) -> usize {
        if item_count < 4 {
            return 1;
        }
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(item_count)
    }

    pub fn par_map_lpt<T, R, W, F>(items: &[T], weight: W, f: F) -> Vec<R>
    where
        T: Sync,
        R: Send,
        W: Fn(&T) -> usize,
        F: Fn(usize, &T) -> R + Sync,
    {
        let n = items.len();
        let threads = Self::worker_count(n);
        if threads <= 1 {
            return items
                .iter()
                .enumerate()
                .map(|(i, item)| f(i, item))
                .collect();
        }

        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by(|&a, &b| {
            weight(&items[b])
                .cmp(&weight(&items[a]))
                .then_with(|| a.cmp(&b))
        });

        let cursor = AtomicUsize::new(0);
        let chunks: Vec<Vec<(usize, R)>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for _ in 0..threads {
                let order_ref = &order;
                let cursor_ref = &cursor;
                let f_ref = &f;
                handles.push(scope.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let pos = cursor_ref.fetch_add(1, Ordering::Relaxed);
                        if pos >= n {
                            break;
                        }
                        let idx = order_ref[pos];
                        local.push((idx, f_ref(idx, &items[idx])));
                    }
                    local
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("worker thread panicked"))
                .collect()
        });

        let mut slots: Vec<Option<R>> = (0..n).map(|_| None).collect();
        for chunk in chunks {
            for (idx, val) in chunk {
                slots[idx] = Some(val);
            }
        }
        slots.into_iter().map(|v| v.unwrap()).collect()
    }

    pub fn par_try_map_lpt<T, R, E, W, F>(items: &[T], weight: W, f: F) -> Result<Vec<R>, E>
    where
        T: Sync,
        R: Send,
        E: Send,
        W: Fn(&T) -> usize,
        F: Fn(usize, &T) -> Result<R, E> + Sync,
    {
        let n = items.len();
        let threads = Self::worker_count(n);
        if threads <= 1 {
            let mut out = Vec::with_capacity(n);
            for (i, item) in items.iter().enumerate() {
                out.push(f(i, item)?);
            }
            return Ok(out);
        }

        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by(|&a, &b| {
            weight(&items[b])
                .cmp(&weight(&items[a]))
                .then_with(|| a.cmp(&b))
        });

        let cursor = AtomicUsize::new(0);
        let chunks: Vec<Result<Vec<(usize, R)>, E>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for _ in 0..threads {
                let order_ref = &order;
                let cursor_ref = &cursor;
                let f_ref = &f;
                handles.push(scope.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let pos = cursor_ref.fetch_add(1, Ordering::Relaxed);
                        if pos >= n {
                            break;
                        }
                        let idx = order_ref[pos];
                        match f_ref(idx, &items[idx]) {
                            Ok(val) => local.push((idx, val)),
                            Err(e) => return Err(e),
                        }
                    }
                    Ok(local)
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("worker thread panicked"))
                .collect()
        });

        let mut slots: Vec<Option<R>> = (0..n).map(|_| None).collect();
        for chunk_res in chunks {
            for (idx, val) in chunk_res? {
                slots[idx] = Some(val);
            }
        }
        Ok(slots.into_iter().map(|v| v.unwrap()).collect())
    }

    pub fn par_for_each_mut_lpt<T, R, W, F>(items: Vec<&mut T>, weight: W, f: F) -> Vec<R>
    where
        T: Send,
        R: Send,
        W: Fn(&T) -> usize,
        F: Fn(&mut T) -> R + Sync,
    {
        let n = items.len();
        let threads = Self::worker_count(n);
        if threads <= 1 {
            return items.into_iter().map(f).collect();
        }

        let mut indexed: Vec<(usize, usize, &mut T)> = items
            .into_iter()
            .enumerate()
            .map(|(i, item)| (i, weight(item), item))
            .collect();
        indexed.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| b.0.cmp(&a.0)));

        let queue: Mutex<Vec<(usize, &mut T)>> =
            Mutex::new(indexed.into_iter().map(|(i, _, item)| (i, item)).collect());

        let chunks: Vec<Vec<(usize, R)>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for _ in 0..threads {
                let queue_ref = &queue;
                let f_ref = &f;
                handles.push(scope.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let next = {
                            let mut guard = queue_ref.lock().expect("queue poisoned");
                            guard.pop()
                        };
                        let Some((idx, item)) = next else {
                            break;
                        };
                        local.push((idx, f_ref(item)));
                    }
                    local
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("worker thread panicked"))
                .collect()
        });

        let mut slots: Vec<Option<R>> = (0..n).map(|_| None).collect();
        for chunk in chunks {
            for (idx, val) in chunk {
                slots[idx] = Some(val);
            }
        }
        slots.into_iter().map(|v| v.unwrap()).collect()
    }
}
